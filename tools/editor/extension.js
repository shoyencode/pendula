"use strict";

const vscode = require("vscode");
const { spawn } = require("child_process");
const path = require("path");

class Client {
  constructor(context, root) {
    this.root = root;
    this.nextId = 1;
    this.pending = new Map();
    this.bytes = Buffer.alloc(0);
    this.generation = 0;
    this.dead = false;
    this.collection = vscode.languages.createDiagnosticCollection("pendula");
    this.output = vscode.window.createOutputChannel("Pendula local");
    this.status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left);
    this.process = spawn("python3", [path.join(context.extensionPath, "pendula_lsp.py")],
      { cwd: root.fsPath, stdio: ["pipe", "pipe", "pipe"] });
    this.process.stdout.on("data", data => this.receive(data));
    this.process.stderr.on("data", data => this.output.append(data.toString()));
    this.process.stdin.on("error", err => this.failed(err.message));
    this.process.on("error", err => this.failed(err.message));
    this.process.on("exit", (code, signal) => this.failed(`Serveur arrêté (${code ?? signal})`));
  }

  failed(message) {
    if (this.dead) return;
    this.dead = true;
    this.collection.clear();
    this.generation++;
    this.status.hide();
    for (const { reject } of this.pending.values()) reject(new Error(message));
    this.pending.clear();
    vscode.window.showErrorMessage(`Pendula : ${message}`);
  }

  send(method, params, response = false) {
    // Nothing answers a stopped server: a request fails now, a notification is dropped.
    if (this.dead) return response ? Promise.reject(new Error("Serveur arrêté")) : undefined;
    const message = { jsonrpc: "2.0", method, params };
    let promise;
    if (response) {
      message.id = this.nextId++;
      promise = new Promise((resolve, reject) => this.pending.set(message.id, { resolve, reject }));
    }
    const body = Buffer.from(JSON.stringify(message), "utf8");
    this.process.stdin.write(`Content-Length: ${body.length}\r\n\r\n`);
    this.process.stdin.write(body);
    return promise;
  }

  receive(chunk) {
    this.bytes = Buffer.concat([this.bytes, chunk]);
    while (true) {
      const end = this.bytes.indexOf("\r\n\r\n");
      if (end < 0) return;
      const match = /^Content-Length: (\d+)$/im.exec(this.bytes.subarray(0, end).toString("ascii"));
      if (!match || Number(match[1]) > 16 * 1024 * 1024) {
        this.process.kill();
        return;
      }
      const length = Number(match[1]);
      if (this.bytes.length < end + 4 + length) return;
      const body = this.bytes.subarray(end + 4, end + 4 + length);
      this.bytes = this.bytes.subarray(end + 4 + length);
      let message;
      try { message = JSON.parse(body.toString("utf8")); }
      catch (_) { this.process.kill(); return; }
      if (message.id !== undefined) {
        const request = this.pending.get(message.id);
        if (request) {
          this.pending.delete(message.id);
          if (message.error) request.reject(new Error(message.error.message));
          else request.resolve(message.result);
        }
      } else if (message.method === "window/showMessage") {
        this.generation++;
        this.status.hide();
        vscode.window.showWarningMessage(message.params.message);
      } else if (message.method === "textDocument/publishDiagnostics") {
        const uri = vscode.Uri.parse(message.params.uri);
        this.collection.set(uri, message.params.diagnostics.map(item => {
          const r = item.range;
          const diagnostic = new vscode.Diagnostic(
            new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character),
            item.message, vscode.DiagnosticSeverity.Error);
          diagnostic.code = item.code;
          diagnostic.source = item.source;
          return diagnostic;
        }));
      }
    }
  }

  async start() {
    await this.send("initialize", { rootUri: this.root.toString(), capabilities: {} }, true);
    this.send("initialized", {});
    for (const doc of vscode.workspace.textDocuments) this.open(doc);
  }

  open(doc) {
    if (doc.uri.scheme === "file" && doc.uri.path.endsWith(".pdl")) {
      this.send("textDocument/didOpen", {
        textDocument: { uri: doc.uri.toString(), text: doc.getText(), languageId: "pendula", version: doc.version }
      });
    }
  }

  dispose() {
    this.dead = true;
    this.collection.dispose();
    this.output.dispose();
    this.status.dispose();
    this.process.kill();
  }
}

function activate(context) {
  let client;
  const disposables = [];
  async function ensureClient() {
    if (client && client.dead) {
      client.dispose();
      client = undefined;
    }
    if (client) return client;
    if (process.platform !== "linux" || process.arch !== "x64") {
      throw new Error("Hôte d'extension Linux x86-64 requis ; le shim Windows ne suffit pas.");
    }
    const folders = vscode.workspace.workspaceFolders || [];
    if (folders.length !== 1 || folders[0].uri.scheme !== "file") {
      throw new Error("Ouvrez exactement un dossier local Linux comme espace de travail.");
    }
    client = new Client(context, folders[0].uri);
    try { await client.start(); }
    catch (error) {
      client.dispose();
      client = undefined;
      throw error;
    }
    return client;
  }
  async function choose(root, title, folders, filters) {
    const selection = await vscode.window.showOpenDialog({
      title, defaultUri: root, canSelectFiles: !folders, canSelectFolders: folders,
      canSelectMany: false, filters
    });
    return selection && selection[0];
  }
  context.subscriptions.push(vscode.commands.registerCommand("pendula.loadReport", async () => {
    try {
      const c = await ensureClient();
      const report = await choose(c.root, "Choisir un rapport JSON verify", false, { JSON: ["json"] });
      if (!report) return;
      const snapshot = await choose(c.root, "Choisir la capture .pds", false, { Capture: ["pds"] });
      if (!snapshot) return;
      const sources = await choose(c.root, "Choisir le dossier fermé des sources", true);
      if (!sources) return;
      c.status.hide();
      const generation = c.generation;
      const result = await c.send("workspace/executeCommand", {
        command: "pendula.loadReport",
        arguments: [{ report: report.toString(), snapshot: snapshot.toString(), sources: sources.toString() }]
      }, true);
      if (c.generation === generation) {
        c.status.text = `Pendula verify: ${result.status}/${result.exitCode}`;
        c.status.tooltip = `Hôte ${result.host}\nSujet ${result.subject}\n${result.message}`;
        c.status.show();
      }
    } catch (error) {
      vscode.window.showErrorMessage(`Pendula : ${error.message}`);
    }
  }));
  context.subscriptions.push(vscode.languages.registerHoverProvider({ language: "pendula", scheme: "file" }, {
    async provideHover(document, position) {
      if (!client || client.dead) return null;
      try {
        const result = await client.send("textDocument/hover", {
          textDocument: { uri: document.uri.toString() },
          position: { line: position.line, character: position.character }
        }, true);
        if (!result) return null;
        const r = result.range;
        return new vscode.Hover(new vscode.MarkdownString().appendText(result.contents.value),
          new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character));
      } catch (error) {
        vscode.window.showErrorMessage(`Pendula : ${error.message}`);
        return null;
      }
    }
  }));
  context.subscriptions.push(vscode.workspace.onDidOpenTextDocument(doc => { if (client) client.open(doc); }));
  context.subscriptions.push(vscode.workspace.onDidChangeTextDocument(event => {
    if (client && event.document.uri.scheme === "file" && event.document.uri.path.endsWith(".pdl")) client.send("textDocument/didChange", {
      textDocument: { uri: event.document.uri.toString(), version: event.document.version },
      contentChanges: [{ text: event.document.getText() }]
    });
  }));
  context.subscriptions.push(vscode.workspace.onDidCloseTextDocument(doc => {
    if (client && doc.uri.scheme === "file" && doc.uri.path.endsWith(".pdl")) client.send("textDocument/didClose", {
      textDocument: { uri: doc.uri.toString() }
    });
  }));
  const watcher = vscode.workspace.createFileSystemWatcher("**/*");
  for (const event of [watcher.onDidCreate, watcher.onDidChange, watcher.onDidDelete]) {
    disposables.push(event(() => {
      if (client) client.send("workspace/didChangeWatchedFiles", { changes: [] });
    }));
  }
  context.subscriptions.push(watcher, ...disposables, { dispose() { if (client) client.dispose(); } });
}

module.exports = { activate };
