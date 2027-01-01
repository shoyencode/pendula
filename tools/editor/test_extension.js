"use strict";

// Runs extension.js against a fake VS Code and a fake language server, then stops the server.
const assert = require("node:assert");
const { EventEmitter } = require("node:events");
const Module = require("node:module");

let server, hover, loadReport, onDialog;
const errors = [];
const nothing = () => ({ dispose() {} });

function spawn() {
  server = Object.assign(new EventEmitter(), {
    stdout: new EventEmitter(), stderr: new EventEmitter(), stdin: new EventEmitter(), kill() {}
  });
  const stdout = server.stdout;
  server.stdin.write = data => {
    if (!String(data).includes('"method":"initialize"')) return;
    const body = JSON.stringify({ jsonrpc: "2.0", id: JSON.parse(data).id, result: {} });
    setImmediate(() => stdout.emit("data", Buffer.from(`Content-Length: ${body.length}\r\n\r\n${body}`)));
  };
  return server;
}

const vscode = {
  StatusBarAlignment: { Left: 1 },
  languages: {
    createDiagnosticCollection: () => ({ clear() {}, dispose() {} }),
    registerHoverProvider: (_, provider) => { hover = provider; return nothing(); }
  },
  commands: { registerCommand: (_, run) => { loadReport = run; return nothing(); } },
  window: {
    createOutputChannel: () => ({ append() {}, dispose() {} }),
    createStatusBarItem: () => ({ show() {}, hide() {}, dispose() {} }),
    showErrorMessage: message => { errors.push(message); },
    showOpenDialog: async () => onDialog()
  },
  workspace: {
    workspaceFolders: [{ uri: { scheme: "file", fsPath: "/", toString: () => "file:///" } }],
    textDocuments: [],
    onDidOpenTextDocument: nothing,
    onDidChangeTextDocument: nothing,
    onDidCloseTextDocument: nothing,
    createFileSystemWatcher: () => ({ onDidCreate: nothing, onDidChange: nothing, onDidDelete: nothing, dispose() {} })
  }
};

const load = Module._load;
Module._load = function (request, ...rest) {
  if (request === "vscode") return vscode;
  if (request === "child_process") return { spawn };
  return load.call(this, request, ...rest);
};

function answered(promise, what) {
  let timer;
  const late = new Promise((_, reject) => { timer = setTimeout(() => reject(new Error(`no answer: ${what}`)), 2000); });
  return Promise.race([promise, late]).finally(() => clearTimeout(timer));
}

async function main() {
  require("./extension.js").activate({ extensionPath: __dirname, subscriptions: [] });
  const document = { uri: { toString: () => "file:///a.pdl" } };
  const position = { line: 0, character: 0 };

  onDialog = () => undefined;
  await answered(loadReport(), "first start");
  server.emit("exit", 1, null);
  assert.strictEqual(await answered(hover.provideHover(document, position), "hover after the server stopped"), null);
  assert.strictEqual(errors.length, 1, "only the stop itself is reported");

  // The server stops while the files are being chosen: the request that follows must fail, not wait.
  errors.length = 0;
  onDialog = () => { server.emit("exit", 1, null); return [{ toString: () => "file:///chosen" }]; };
  await answered(loadReport(), "request sent to a stopped server");
  assert.deepStrictEqual(errors, ["Pendula : Serveur arrêté (1)", "Pendula : Serveur arrêté"]);
  console.log("editor extension: OK");
}

main().catch(error => { console.error(error.message); process.exit(1); });
