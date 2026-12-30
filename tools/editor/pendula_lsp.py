#!/usr/bin/env python3
"""Read-only, local LSP adapter for explicitly selected Pendula reports."""

import hashlib
import json
import os
import re
import stat
import sys
import threading
import time
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit


MAX_FILE = 8 * 1024 * 1024
MAX_MESSAGE = 16 * 1024 * 1024
MAX_ENTRIES = 256
HASH = re.compile(r"^[0-9a-f]{64}$")
STATUSES = {"PROVED": 0, "REFUTED": 1, "INDETERMINATE": 2}
STRICT_GOALS = {
    "domain_inhabited": "INHABITED",
    "total_correctness": "PROVED",
    "postconditions_defined": "PROVED",
    "result_uniqueness": "PROVED",
}
ACTION = "Régénérez la capture .pds et le rapport verify, puis rechargez-les."


class Invalid(ValueError):
    pass


def fail(message):
    raise Invalid(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            fail("Champ JSON dupliqué")
        result[key] = value
    return result


def parse_json(data):
    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                          parse_constant=lambda _: fail("Nombre JSON invalide"))
    except (UnicodeError, json.JSONDecodeError, RecursionError) as exc:
        raise Invalid("JSON UTF-8 invalide") from exc


def require(condition, message):
    if not condition:
        fail(message)


def obj(value):
    require(isinstance(value, dict), "Objet attendu")
    return value


def string(value):
    require(isinstance(value, str) and len(value) <= MAX_FILE, "Chaîne invalide")
    return value


def array(value):
    require(isinstance(value, list) and len(value) <= 10000, "Liste invalide")
    return value


def uri_path(uri):
    parts = urlsplit(string(uri))
    require(parts.scheme == "file" and parts.netloc in ("", "localhost") and
            not parts.query and not parts.fragment, "URI locale attendue")
    path = unquote(parts.path, errors="strict")
    require(path.startswith("/") and "\0" not in path, "URI de fichier invalide")
    return Path(path)


def as_uri(path):
    return "file://" + quote(str(path), safe="/")


def inside(root, path):
    require(path.is_absolute() and ".." not in path.parts, "Chemin non absolu ou non confiné")
    try:
        rel = path.relative_to(root)
    except ValueError:
        fail("Chemin hors de l'espace de travail")
    return path


def open_directory(root, root_fd, path):
    inside(root, path)
    fd = os.dup(root_fd)
    try:
        for part in path.relative_to(root).parts:
            next_fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = next_fd
        return fd
    except OSError:
        os.close(fd)
        raise


def read_file(root, root_fd, path):
    inside(root, path)
    parent = open_directory(root, root_fd, path.parent)
    try:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    finally:
        os.close(parent)
    try:
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and
                info.st_size <= MAX_FILE, "Fichier non régulier ou trop grand")
        with os.fdopen(fd, "rb") as stream:
            fd = -1
            data = stream.read(MAX_FILE + 1)
        require(len(data) <= MAX_FILE, "Fichier trop grand")
        return data
    finally:
        if fd != -1:
            os.close(fd)


def position(text, line, column):
    require(type(line) is int and type(column) is int and line >= 1 and column >= 1,
            "Position invalide")
    lines = text.split("\n")
    require(line <= len(lines), "Ligne hors source")
    content = lines[line - 1]
    if content.endswith("\r"):
        content = content[:-1]
    require(column <= len(content) + 1, "Colonne hors source")
    prefix = content[:column - 1]
    return {"line": line - 1, "character": len(prefix.encode("utf-16-le")) // 2}


def location(value, inputs):
    if value is None:
        return None
    value = obj(value)
    name = string(value.get("file"))
    require(name in inputs, "Site hors de la capture")
    text = inputs[name]
    start = position(text, value.get("line"), value.get("column"))
    end = position(text, value.get("endLine"), value.get("endColumn"))
    require((start["line"], start["character"]) <= (end["line"], end["character"]),
            "Intervalle inversé")
    # Offset fields, when supplied, must agree with the reported positions.
    lines = text.split("\n")
    def offset(line, col, normalized):
        prefix = "\n".join(lines[:line - 1])
        if line > 1:
            prefix += "\n"
        prefix += lines[line - 1][:col - 1]
        if normalized:
            prefix = prefix.replace("\r\n", "\n")
        return len(prefix.encode("utf-8"))
    for field, line, col, normalized in (
        ("rawByteStart", value["line"], value["column"], False),
        ("rawByteEnd", value["endLine"], value["endColumn"], False),
        ("normalizedByteStart", value["line"], value["column"], True),
        ("normalizedByteEnd", value["endLine"], value["endColumn"], True),
    ):
        if field in value:
            require(type(value[field]) is int and value[field] == offset(line, col, normalized),
                    "Offsets et position incompatibles")
    return name, {"start": start, "end": end}


def value_shape(value, tables, depth=0):
    require(depth <= 32, "Valeur trop imbriquée")
    if type(value) is bool:
        return
    if type(value) is int:
        require(-2147483648 <= value <= 2147483647, "Valeur I32 invalide")
        return
    value = obj(value)
    kind = value.get("kind")
    if kind == "record":
        require(string(value.get("type")), "Type absent")
        fields = obj(value.get("fields"))
        require(fields, "Enregistrement vide")
        for field in fields.values():
            value_shape(field, tables, depth + 1)
    elif kind == "table" and tables:
        require(set(value) == {"kind", "type", "entries"} and string(value.get("type")),
                "Table invalide")
        entries = array(value.get("entries"))
        require(len(entries) <= 2, "Table trop grande")
        for entry in entries:
            require(set(obj(entry)) == {"key", "quantite", "titulaire"}, "Entrée invalide")
            for n in entry.values():
                require(type(n) is int and -2147483648 <= n <= 2147483647, "Entrée I32 invalide")
    elif kind == "ok":
        value_shape(value.get("value"), tables, depth + 1)
    elif kind == "error":
        string(value.get("reason"))
    else:
        fail("Valeur de témoin invalide")


def witness_shape(witness, tables):
    if witness is None:
        return
    witness = obj(witness)
    require(all(k in witness for k in ("inputs", "allowedResults", "candidate", "before", "after")),
            "Témoin incomplet")
    for value in obj(witness["inputs"]).values():
        value_shape(value, tables)
    for value in array(witness["allowedResults"]):
        value_shape(value, tables)
    for key in ("candidate", "before", "after"):
        if witness[key] is not None:
            value_shape(witness[key], tables)


def changes_shape(changes):
    for change in array(changes):
        change = obj(change)
        string(change.get("kind"))
        string(change.get("name"))
        for key in ("oldValue", "newValue"):
            require(key in change and (change[key] is None or isinstance(change[key], str)),
                    "Changement invalide")


def validate(report, snapshot, snapshot_path):
    report = obj(report)
    require(report.get("schemaVersion") in ("1.0", "1.1", "1.2", "1.3"),
            "Version JSON non prise en charge (1.0, 1.1, 1.2, 1.3 uniquement)")
    require(report.get("command") == "verify" and report.get("scope") == "library",
            "Commande ou portée non prise en charge")
    status = report.get("status")
    require(status in STATUSES and type(report.get("exitCode")) is int and
            report["exitCode"] == STATUSES[status], "Statut et code incohérents")
    require(report.get("target") == "K/2" and report.get("publication") is False and
            report.get("approval") == "unchecked" and report.get("compilation") == "SUCCEEDED" and
            report.get("tests") == "NOT_RUN" and report.get("baseline") is None,
            "Enveloppe verify incompatible")
    require(report.get("language") in ("fr", "en") and type(report.get("verbose")) is bool,
            "Enveloppe JSON invalide")
    string(report.get("host"))
    require(report["host"], "Hôte absent")
    profiles = {
        "1.0": ("pendula-proof/2.1:library:strict:axioms=none", "1D.1", "pure-i32-v1"),
        "1.1": ("pendula-proof/2.2:library:strict:records:axioms=none", "2A.1", "pure-records-v1"),
        "1.3": ("pendula-proof/2.3:library:strict:tables:axioms=none", "2E.1", "pure-tables-v1"),
    }
    version = report["schemaVersion"]
    proof_profile, front, policy = profiles["1.0" if version == "1.2" else version]
    require(report.get("profile") == proof_profile, "Profil de preuve incompatible")
    for field in ("snapshot", "subject"):
        require(isinstance(report.get(field), str) and HASH.fullmatch(report[field]),
                "Identité absente ou invalide")
    digest = hashlib.sha256(snapshot).hexdigest()
    require(report["snapshot"] == digest and snapshot_path.name == digest + ".pds",
            "Identité de capture incompatible")
    package = obj(parse_json(snapshot))
    require(set(package) == {"inputs", "profile"}, "Capture invalide")
    expected_profile = (f"pendula-snapshot/1 front={front} "
                        "lean=4.37.1@6be762c4573d467cf3159beda61a8e74cc269a36 "
                        f"target=K/2 scope=library policy={policy} axioms=none proof=none")
    require(package["profile"] == expected_profile, "Profil de capture non pris en charge")
    if version == "1.2":
        provenance = obj(report.get("provenance"))
        require(set(provenance) == {"edition", "policy", "package", "frontend", "reader", "toolchain", "host"},
                "Provenance incomplète")
        for item in provenance.values():
            item = obj(item)
            require(set(item) == {"declared", "verification"} and item["verification"] == "UNKNOWN",
                    "Provenance non déclarative")
            if item["declared"] is not None:
                string(item["declared"])
        require(provenance["policy"]["declared"] == proof_profile and
                provenance["frontend"]["declared"] == expected_profile and
                provenance["host"]["declared"] == report["host"], "Déclarations de provenance incohérentes")
    if "snapshotProfile" in report:
        require(report["snapshotProfile"] == package["profile"], "Profil de capture incompatible")
    entries = array(package["inputs"])
    require(0 < len(entries) <= MAX_ENTRIES, "Nombre de sources invalide")
    inputs = {}
    names = []
    for entry in entries:
        entry = obj(entry)
        require(set(entry) == {"path", "text"}, "Entrée de capture invalide")
        name, text = string(entry["path"]), string(entry["text"])
        require(name.endswith(".pdl") and name.count(".") == 1 and name[:-4] and
                all(c.isalnum() or c in "_-" for c in name[:-4]) and
                name.lower() not in [n.lower() for n in names],
                "Nom de source invalide")
        stem = name[:-4].lower()
        require(stem not in ("con", "prn", "aux", "nul") and
                not re.fullmatch(r"(com|lpt)[1-9]", stem), "Nom réservé")
        inputs[name] = text
        names.append(name)
    require(names == sorted(names), "Ordre de capture invalide")
    functions = array(report.get("functions"))
    require(functions, "Rapport sans fonctions")
    coverage = obj(report.get("coverage"))
    for key in ("functions", "withPostconditions"):
        require(type(coverage.get(key)) is int and coverage[key] >= 0, "Couverture invalide")
    obj(coverage.get("byProperty"))
    changes_shape(report.get("changes"))
    if report["schemaVersion"] in ("1.1", "1.3"):
        for record in array(report.get("records")):
            record = obj(record)
            require(string(record.get("name")), "Nom de record absent")
            fields = array(record.get("fields"))
            require(fields, "Record vide")
            for field in fields:
                field = obj(field)
                string(field.get("name"))
                string(field.get("type"))
        require("baselineRecords" in report and report["baselineRecords"] is None, "Référence inattendue")
    if report["schemaVersion"] == "1.3":
        tables = array(report.get("tables"))
        require(tables, "Tables absentes")
        for table in tables:
            table = obj(table)
            require(set(table) == {"name", "capacity", "payload"} and
                    table.get("capacity") == 2 and type(table["capacity"]) is int and
                    string(table.get("name")) and string(table.get("payload")), "Table invalide")
    if report["verbose"]:
        require(all(isinstance(x, str) for x in array(report.get("assumptions"))) and
                report.get("axioms") == [], "Hypothèses invalides")
        require(all(type(x) is int and x > 0 for x in obj(report.get("budgets")).values()),
                "Budgets invalides")
        for field in ("constants", "imports"):
            array(report.get(field))
        string(report.get("toolchain"))
        require(report.get("snapshotProfile") == package["profile"] and
                "baselineK" in report and report["baselineK"] is None, "Détail invalide")
    function_statuses = set()
    for function in functions:
        function = obj(function)
        string(function.get("name"))
        function_status = string(function.get("status"))
        require(function.get("sourceVersion") == "current" and function_status in STATUSES,
                "Fonction incompatible")
        function_statuses.add(function_status)
        require(location(function.get("location"), inputs) is not None, "Site fonction absent")
        changes_shape(function.get("changes"))
        require("classification" in function and
                (function["classification"] is None or isinstance(function["classification"], str)),
                "Classification invalide")
        if report["schemaVersion"] == "1.3":
            require(type(function.get("slots")) is int and function["slots"] >= 1, "Slots invalides")
        if report["verbose"]:
            require(all(isinstance(x, str) for x in array(function.get("variables"))),
                    "Variables invalides")
            string(function.get("resolved"))
        for clause in array(function.get("clauses")):
            clause = obj(clause)
            for field in ("label", "kind", "expression"):
                string(clause.get(field))
            require(location(clause.get("location"), inputs) is not None, "Site clause absent")
        goal_statuses = {}
        for obligation in array(function.get("obligations")):
            obligation = obj(obligation)
            goal = string(obligation.get("id"))
            require(goal not in goal_statuses, "Obligation dupliquée")
            goal_statuses[goal] = string(obligation.get("status"))
            require("witness" in obligation, "Témoin absent")
            witness_shape(obligation["witness"], report["schemaVersion"] == "1.3")
            if report["verbose"]:
                string(obligation.get("statement"))
                require(obligation.get("quantifier") in ("exists", "forall_not"),
                        "Quantificateur invalide")
        if function_status == "PROVED":
            require(goal_statuses == STRICT_GOALS, "Fonction PROVED et obligations incohérentes")
    # The rendered summary gives refutation priority over incompleteness.
    combined = next(item for item in ("REFUTED", "INDETERMINATE", "PROVED")
                    if item in function_statuses)
    require(status == combined, "Statuts du rapport et des fonctions incohérents")
    for diagnostic in array(report.get("diagnostics")):
        diagnostic = obj(diagnostic)
        require(re.fullmatch(r"P[0-9]{4}", string(diagnostic.get("code"))),
                "Code diagnostic invalide")
        for field in ("kind", "status", "category", "message", "suggestion"):
            string(diagnostic.get(field))
        require(status != "PROVED" and diagnostic["status"] in ("REFUTED", "INDETERMINATE")
                and (status != "INDETERMINATE" or diagnostic["status"] == status),
                "Statuts du rapport et du diagnostic incohérents")
        require(diagnostic.get("severity") == "error" and
                diagnostic.get("sourceVersion") == "current", "Diagnostic incompatible")
        for field in ("function", "owner", "clause", "obligation", "reason"):
            require(field in diagnostic and
                    (diagnostic[field] is None or isinstance(diagnostic[field], str)),
                    "Champ diagnostic invalide")
        require(all(isinstance(x, str) for x in array(diagnostic.get("clauses"))),
                "Clauses invalides")
        for field in ("location", "clauseLocation"):
            require(field in diagnostic, "Site absent du rapport")
            location(diagnostic[field], inputs)
        require("counterexample" in diagnostic, "Témoin absent du rapport")
        witness_shape(diagnostic["counterexample"], report["schemaVersion"] == "1.3")
        if "observedResult" in diagnostic and diagnostic["observedResult"] is not None:
            value_shape(diagnostic["observedResult"], report["schemaVersion"] == "1.3")
    return inputs


class Server:
    def __init__(self):
        self.lock = threading.RLock()
        self.write_lock = threading.Lock()
        self.root = None
        self.root_fd = None
        self.loaded = None
        self.buffers = {}
        self.buffer_overflow = False
        self.published = set()
        self.stopped = False

    def send(self, message):
        data = json.dumps(message, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        with self.write_lock:
            sys.stdout.buffer.write(b"Content-Length: " + str(len(data)).encode() + b"\r\n\r\n" + data)
            sys.stdout.buffer.flush()

    def notify(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def clear(self, reason=None):
        if self.loaded is None:
            return
        self.loaded = None
        for uri in self.published:
            self.notify("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": []})
        self.published.clear()
        if reason is not None:
            self.notify("window/showMessage", {"type": 2, "message": reason + " " + ACTION})

    def fresh(self):
        data = self.loaded
        if data is None:
            return False
        try:
            require(not self.buffer_overflow, "Trop de tampons ouverts : redémarrez le serveur")
            anchored = os.fstat(self.root_fd)
            current = os.stat(self.root, follow_symlinks=False)
            require((anchored.st_dev, anchored.st_ino) == (current.st_dev, current.st_ino) and
                    str(self.root.resolve()) == str(self.root), "Racine de travail remplacée")
            require(read_file(self.root, self.root_fd, data["report_path"]) == data["report_bytes"] and
                    read_file(self.root, self.root_fd, data["snapshot_path"]) == data["snapshot_bytes"],
                    "Rapport ou capture modifié")
            source_dir = data["source_dir"]
            fd = open_directory(self.root, self.root_fd, source_dir)
            try:
                require(sorted(os.listdir(fd)) == sorted(data["inputs"]), "Inventaire modifié")
            finally:
                os.close(fd)
            for name, text in data["inputs"].items():
                path = source_dir / name
                expected = text.encode("utf-8")
                require(read_file(self.root, self.root_fd, path) == expected, "Source modifiée : " + name)
                uri = as_uri(path)
                if uri in self.buffers:
                    require(self.buffers[uri] == text, "Tampon modifié : " + name)
            return True
        except (OSError, Invalid, UnicodeError) as exc:
            self.clear("Rapport périmé ou illisible : " + str(exc))
            return False

    def load(self, args):
        require(self.root is not None, "Espace de travail non initialisé")
        self.clear()
        require(isinstance(args, list) and len(args) == 1, "Sélection explicite requise")
        selection = obj(args[0])
        require(set(selection) == {"report", "snapshot", "sources"}, "Sélection invalide")
        report_path = uri_path(selection["report"])
        snapshot_path = uri_path(selection["snapshot"])
        source_dir = uri_path(selection["sources"])
        fd = open_directory(self.root, self.root_fd, source_dir)
        os.close(fd)
        report_bytes = read_file(self.root, self.root_fd, report_path)
        snapshot_bytes = read_file(self.root, self.root_fd, snapshot_path)
        report = parse_json(report_bytes)
        inputs = validate(report, snapshot_bytes, snapshot_path)
        self.loaded = {"report": report, "report_bytes": report_bytes, "report_path": report_path,
                       "snapshot_bytes": snapshot_bytes, "snapshot_path": snapshot_path,
                       "source_dir": source_dir, "inputs": inputs}
        require(self.fresh(), "Sources, capture ou rapport périmés")
        grouped = {}
        for item in report["diagnostics"]:
            loc = location(item["location"], inputs)
            if loc is None:
                continue
            name, rng = loc
            uri = as_uri(source_dir / name)
            message = (f'{item["message"]}\nClause: {item["clause"] or "absente"}; '
                       f'fonction: {item["function"] or "absente"}; '
                       f'obligation: {item["obligation"] or "absente"}; '
                       f'hôte: {report["host"]}; état: {item["status"]}\n{item["suggestion"]}')
            grouped.setdefault(uri, []).append({"range": rng, "severity": 1, "code": item["code"],
                                               "source": "Pendula verify", "message": message})
        for uri, diagnostics in grouped.items():
            self.notify("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": diagnostics})
            self.published.add(uri)
        return {"status": report["status"], "exitCode": report["exitCode"],
                "host": report["host"], "subject": report["subject"],
                "message": "Faits du rapport local, sans approbation ni attestation."}

    def hover(self, params):
        if not self.fresh():
            return None
        doc = obj(params.get("textDocument"))
        uri = as_uri(uri_path(doc.get("uri")))
        point = obj(params.get("position"))
        line, col = point.get("line"), point.get("character")
        require(type(line) is int and type(col) is int and line >= 0 and col >= 0,
                "Position LSP invalide")
        data = self.loaded
        report = data["report"]
        for function in report["functions"]:
            for clause in function["clauses"]:
                name, rng = location(clause["location"], data["inputs"])
                if uri != as_uri(data["source_dir"] / name):
                    continue
                start = (rng["start"]["line"], rng["start"]["character"])
                end = (rng["end"]["line"], rng["end"]["character"])
                if not start <= (line, col) < end:
                    continue
                details = [f'Rapport verify local : {report["status"]}/{report["exitCode"]}',
                           f'Hôte : {report["host"]}', f'Fonction : {function["name"]}',
                           f'Clause : {clause["label"]} ({clause["kind"]})',
                           "Obligations de la fonction (pas une preuve propre à la clause) :"]
                for goal in function["obligations"]:
                    details.append(f'  {goal["id"]} : {goal["status"]}')
                    if "statement" in goal:
                        details.append("    " + goal["statement"])
                    if goal["witness"] is not None:
                        details.append("    Témoin : " + json.dumps(goal["witness"], ensure_ascii=False))
                for item in report["diagnostics"]:
                    if (item["function"] == function["name"] and item["clause"] == clause["label"]
                            and item["clauseLocation"] == clause["location"]):
                        details.append(f'Diagnostic {item["code"]} : {item["status"]}; '
                                       f'obligation : {item["obligation"] or "absente"}')
                        if item["counterexample"] is not None:
                            details.append("Témoin : " + json.dumps(item["counterexample"], ensure_ascii=False))
                details.append("Faits non approuvés ; fraîcheur locale ≠ preuve ou attestation.")
                return {"contents": {"kind": "plaintext", "value": "\n".join(details)}, "range": rng}
        return None

    def set_buffer(self, uri, text):
        uri = as_uri(uri_path(uri))
        require(isinstance(text, str), "Texte de tampon invalide")
        if uri not in self.buffers and len(self.buffers) >= MAX_ENTRIES:
            self.buffer_overflow = True
            self.clear("Trop de tampons ouverts.")
            return
        self.buffers[uri] = text if len(text.encode("utf-8")) <= MAX_FILE else None
        self.fresh()

    def handle(self, method, params):
        params = params or {}
        if method == "initialize":
            require(self.root is None, "Serveur déjà initialisé")
            root = uri_path(params.get("rootUri"))
            require(root.is_dir() and not root.is_symlink() and root.resolve() == root,
                    "Racine non locale ou contenant un lien")
            self.root = root
            self.root_fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
            return {"capabilities": {"positionEncoding": "utf-16", "textDocumentSync": 1,
                                     "hoverProvider": True,
                                     "executeCommandProvider": {"commands": ["pendula.loadReport"]}}}
        if method == "initialized":
            return None
        if method == "shutdown":
            self.stopped = True
            return None
        if method == "exit":
            self.stopped = True
            return None
        if method == "workspace/executeCommand":
            require(params.get("command") == "pendula.loadReport", "Commande inconnue")
            return self.load(params.get("arguments"))
        if method == "textDocument/hover":
            return self.hover(params)
        if method == "textDocument/didOpen":
            doc = obj(params.get("textDocument"))
            self.set_buffer(doc.get("uri"), doc.get("text"))
        elif method == "textDocument/didChange":
            doc = obj(params.get("textDocument"))
            changes = array(params.get("contentChanges"))
            require(len(changes) == 1 and "range" not in obj(changes[0]), "Modification complète requise")
            self.set_buffer(doc.get("uri"), changes[0].get("text"))
        elif method == "textDocument/didClose":
            self.buffers.pop(as_uri(uri_path(obj(params.get("textDocument")).get("uri"))), None)
            self.fresh()
        elif method in ("workspace/didChangeWatchedFiles", "textDocument/didSave"):
            self.fresh()
        return None

    def monitor(self):
        while not self.stopped:
            time.sleep(0.5)
            with self.lock:
                if self.loaded is not None:
                    self.fresh()

    def run(self):
        threading.Thread(target=self.monitor, daemon=True).start()
        stream = sys.stdin.buffer
        while not self.stopped:
            headers = {}
            while True:
                line = stream.readline(8193)
                if not line:
                    return
                require(len(line) <= 8192, "En-tête trop grand")
                if line in (b"\r\n", b"\n"):
                    break
                key, sep, value = line.partition(b":")
                require(sep and key.lower() not in headers, "En-tête invalide")
                headers[key.lower()] = value.strip()
            length = int(headers.get(b"content-length", b"-1"))
            require(0 <= length <= MAX_MESSAGE, "Message trop grand")
            payload = stream.read(length)
            require(len(payload) == length, "Message tronqué")
            message = obj(parse_json(payload))
            method = string(message.get("method"))
            with self.lock:
                try:
                    result = self.handle(method, message.get("params"))
                    if "id" in message:
                        self.send({"jsonrpc": "2.0", "id": message["id"], "result": result})
                except (Invalid, OSError, UnicodeError, KeyError, TypeError, ValueError) as exc:
                    if "id" in message:
                        self.send({"jsonrpc": "2.0", "id": message["id"],
                                   "error": {"code": -32602, "message": str(exc)}})
                    else:
                        self.clear("Événement invalide : " + str(exc))


if __name__ == "__main__":
    try:
        Server().run()
    except (Invalid, OSError, UnicodeError, ValueError) as exc:
        print("Pendula LSP : " + str(exc), file=sys.stderr)
        sys.exit(1)
