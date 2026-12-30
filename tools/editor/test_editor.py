import hashlib
import importlib.util
import json
import os
from pathlib import Path
import queue
import shutil
import subprocess
import tempfile
import threading
import unittest


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("pendula_lsp", HERE / "pendula_lsp.py")
lsp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lsp)


class Transport:
    def __init__(self):
        self.proc = subprocess.Popen(
            ["python3", str(HERE / "pendula_lsp.py")],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.messages = queue.Queue()
        self.next_id = 1
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        while True:
            line = self.proc.stdout.readline()
            if not line:
                return
            length = int(line.split(b":", 1)[1])
            assert self.proc.stdout.readline() == b"\r\n"
            self.messages.put(json.loads(self.proc.stdout.read(length)))

    def send(self, method, params, request=False):
        message = {"jsonrpc": "2.0", "method": method, "params": params}
        if request:
            message["id"] = self.next_id
            self.next_id += 1
        body = json.dumps(message, ensure_ascii=False).encode()
        self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.proc.stdin.flush()
        return message.get("id")

    def until(self, predicate):
        seen = []
        while True:
            item = self.messages.get(timeout=8)
            seen.append(item)
            if predicate(item):
                return item, seen

    def request(self, method, params):
        ident = self.send(method, params, True)
        return self.until(lambda m: m.get("id") == ident)

    def close(self):
        if self.proc.poll() is None:
            self.send("exit", {})
        self.proc.wait(timeout=8)
        self.proc.stdin.close()
        self.proc.stdout.close()
        self.proc.stderr.close()


class EditorTests(unittest.TestCase):
    def setUp(self):
        reference = os.environ.get("PENDULA_5A_FIXTURES")
        if not reference:
            self.skipTest("PENDULA_5A_FIXTURES doit désigner les rapports locaux J5")
        self.tmp = tempfile.TemporaryDirectory(prefix="pendula-editor-test-")
        self.root = Path(self.tmp.name)
        for name in ("examples", "examples-precise"):
            shutil.copytree(Path(reference) / name, self.root / name)
        additional = os.environ.get("PENDULA_5A_ADDITIONAL")
        if additional:
            for name in ("examples-records", "examples-tables"):
                shutil.copytree(Path(additional) / name, self.root / name)
                shutil.copytree(Path(additional).parent / name, self.root / name / "sources")
        self.transport = Transport()
        response, _ = self.transport.request("initialize", {"rootUri": self.root.as_uri()})
        self.assertEqual(response["result"]["capabilities"]["positionEncoding"], "utf-16")
        self.transport.send("initialized", {})

    def tearDown(self):
        if hasattr(self, "transport"):
            self.transport.close()
            self.tmp.cleanup()

    def selection(self, name="examples"):
        folder = self.root / name
        return {"report": (folder / "verify.json").as_uri(),
                "snapshot": next(folder.glob("*.pds")).as_uri(),
                "sources": (folder / "sources").as_uri()}

    def load(self, selection):
        return self.transport.request("workspace/executeCommand", {
            "command": "pendula.loadReport", "arguments": [selection]})

    def hover(self, source, line, character):
        return self.transport.request("textDocument/hover", {
            "textDocument": {"uri": source.as_uri()},
            "position": {"line": line, "character": character}})[0]

    def test_real_refuted_report_hover_and_buffer_invalidation(self):
        selection = self.selection()
        result, seen = self.load(selection)
        self.assertEqual((result["result"]["status"], result["result"]["exitCode"]), ("REFUTED", 1))
        diagnostics = [m for m in seen if m.get("method") == "textDocument/publishDiagnostics"]
        self.assertEqual(diagnostics[0]["params"]["diagnostics"][0]["code"], "P1001")
        source = self.root / "examples" / "sources" / "Demo.pdl"
        hover = self.hover(source, 17, 10)["result"]["contents"]["value"]
        for fact in ("monotone", "result_uniqueness", "P1001", '"n": 0',
                     '"allowedResults": [1, 0]', "REFUTED"):
            self.assertIn(fact, hover)
        self.assertIsNone(self.hover(source, 17, 18)["result"])
        text = source.read_bytes().decode("utf-8")
        self.transport.send("textDocument/didOpen", {"textDocument": {
            "uri": source.as_uri(), "text": text}})
        self.transport.send("textDocument/didChange", {"textDocument": {"uri": source.as_uri()},
                                                        "contentChanges": [{"text": text + " "}]})
        _, seen = self.transport.until(lambda m: m.get("method") == "window/showMessage")
        self.assertTrue(any(m.get("method") == "textDocument/publishDiagnostics"
                            and not m["params"]["diagnostics"] for m in seen))
        self.assertIsNone(self.hover(source, 17, 10)["result"])

    def test_explicit_replacement_clears_diagnostics_without_stale_warning(self):
        self.assertEqual(self.load(self.selection())[0]["result"]["status"], "REFUTED")
        result, seen = self.load(self.selection("examples-precise"))
        self.assertEqual(result["result"]["status"], "PROVED")
        self.assertEqual([m["params"]["diagnostics"] for m in seen
                          if m.get("method") == "textDocument/publishDiagnostics"], [[]])
        self.assertFalse(any(m.get("method") == "window/showMessage" for m in seen))
        self.assertIsNone(self.hover(self.root / "examples" / "sources" / "Demo.pdl", 17, 10)["result"])

    def test_real_proved_report_and_import_change(self):
        result, _ = self.load(self.selection("examples-precise"))
        self.assertEqual((result["result"]["status"], result["result"]["exitCode"]), ("PROVED", 0))
        precise = self.root / "examples-precise"
        report = json.loads((precise / "verify.json").read_bytes())
        site = report["functions"][0]["clauses"][0]["location"]
        source = precise / "sources" / site["file"]
        self.assertIn("PROVED/0", self.hover(source, site["line"] - 1, site["column"] - 1)
                      ["result"]["contents"]["value"])
        original = source.read_bytes()
        source.write_bytes(original + b"\n")
        self.assertIsNone(self.hover(source, site["line"] - 1, site["column"] - 1)["result"])
        source.write_bytes(original)
        # The J5 examples capture includes imports; editing one invalidates the whole closure.
        result, _ = self.load(self.selection())
        self.assertEqual(result["result"]["status"], "REFUTED")
        source = self.root / "examples" / "sources" / "Policy.pdl"
        source.write_bytes(source.read_bytes() + b"\n")
        self.transport.until(lambda m: m.get("method") == "textDocument/publishDiagnostics"
                             and not m["params"]["diagnostics"])
        self.assertIsNone(self.hover(self.root / "examples" / "sources" / "Demo.pdl", 17, 10)["result"])

    def test_invalid_reports_clear_previous_selection(self):
        result, _ = self.load(self.selection())
        self.assertIn("result", result)
        report_path = self.root / "examples" / "verify.json"
        original = json.loads(report_path.read_bytes())
        for patch in ({"schemaVersion": "1.2"}, {"command": "prove"},
                      {"exitCode": 0}, {"subject": None}, {"scope": "baseline-functions"}):
            report = dict(original)
            report.update(patch)
            report_path.write_text(json.dumps(report), encoding="utf-8")
            result, _ = self.load(self.selection())
            self.assertIn("error", result, patch)
            self.assertIsNone(self.hover(self.root / "examples" / "sources" / "Demo.pdl", 17, 10)["result"])

    def test_scalar_schema_12_loads_without_treating_provenance_as_attestation(self):
        selection = self.selection("examples-precise")
        report_path = self.root / "examples-precise" / "verify.json"
        report = json.loads(report_path.read_bytes())
        report["schemaVersion"] = "1.2"
        report["provenance"] = {key: {"declared": value, "verification": "UNKNOWN"}
                                for key, value in {
            "edition": None, "policy": report["profile"], "package": None,
            "frontend": report["snapshotProfile"], "reader": None,
            "toolchain": report["toolchain"], "host": report["host"],
        }.items()}
        report_path.write_text(json.dumps(report), encoding="utf-8")
        self.assertEqual(self.load(selection)[0]["result"]["status"], "PROVED")
        report["provenance"]["reader"]["verification"] = "VERIFIED"
        report_path.write_text(json.dumps(report), encoding="utf-8")
        self.assertIn("error", self.load(selection)[0])

    def test_proved_claim_conflicting_with_report_details_is_refused(self):
        weak = self.root / "examples" / "verify.json"
        report = json.loads(weak.read_bytes())
        finding = report["diagnostics"][0]
        report.update(status="PROVED", exitCode=0)
        weak.write_text(json.dumps(report), encoding="utf-8")
        self.assertIn("error", self.load(self.selection())[0])

        selection = self.selection("examples-precise")
        precise = self.root / "examples-precise" / "verify.json"
        report = json.loads(precise.read_bytes())
        report["diagnostics"] = [dict(finding, location=None, clauseLocation=None)]
        precise.write_text(json.dumps(report), encoding="utf-8")
        self.assertIn("error", self.load(selection)[0])

        report["diagnostics"] = []
        goal = next(item for item in report["functions"][0]["obligations"]
                    if item["id"] == "result_uniqueness")
        goal["status"] = "INDETERMINATE"
        precise.write_text(json.dumps(report), encoding="utf-8")
        self.assertIn("error", self.load(selection)[0])

    def test_wrong_capture_and_missing_source(self):
        selection = self.selection()
        selection["snapshot"] = self.selection("examples-precise")["snapshot"]
        self.assertIn("error", self.load(selection)[0])
        (self.root / "examples" / "sources" / "Policy.pdl").unlink()
        self.assertIn("error", self.load(self.selection())[0])

    def test_bad_location_and_confined_selection(self):
        selection = self.selection()
        report_path = self.root / "examples" / "verify.json"
        report = json.loads(report_path.read_bytes())
        report["diagnostics"][0]["location"] = None
        report_path.write_text(json.dumps(report), encoding="utf-8")
        result, seen = self.load(selection)
        self.assertIn("result", result)
        self.assertFalse(any(m.get("method") == "textDocument/publishDiagnostics" and
                             m["params"]["diagnostics"] for m in seen))
        # A site-less diagnostic is not placed at a guessed source position.
        report["diagnostics"][0]["location"] = report["diagnostics"][0]["clauseLocation"]
        report["diagnostics"][0]["location"]["rawByteStart"] += 1
        report_path.write_text(json.dumps(report), encoding="utf-8")
        self.assertIn("error", self.load(selection)[0])
        selection["report"] = Path("/etc/passwd").as_uri()
        self.assertIn("error", self.load(selection)[0])

    def test_symlink_source_is_refused(self):
        source = self.root / "examples" / "sources" / "Policy.pdl"
        data = source.read_bytes()
        source.unlink()
        other = self.root / "policy-copy"
        other.write_bytes(data)
        source.symlink_to(other)
        self.assertIn("error", self.load(self.selection())[0])

    def test_real_record_and_table_reports(self):
        if not os.environ.get("PENDULA_5A_ADDITIONAL"):
            self.skipTest("PENDULA_5A_ADDITIONAL doit désigner les rapports 1.1 et 1.3")
        for name, status, code in (("examples-records", "PROVED", 0),
                                   ("examples-tables", "INDETERMINATE", 2)):
            result, _ = self.load(self.selection(name))
            self.assertEqual((result["result"]["status"], result["result"]["exitCode"]),
                             (status, code))

    def test_unicode_crlf_and_invalid_location(self):
        self.assertEqual(lsp.position("a😀b\r\nx", 1, 3), {"line": 0, "character": 3})
        self.assertEqual(lsp.position("a😀b\r\nx", 2, 1), {"line": 1, "character": 0})
        with self.assertRaises(lsp.Invalid):
            lsp.position("a😀b\r\nx", 1, 5)
        selection = self.selection()
        folder = self.root / "examples"
        report_path = folder / "verify.json"
        report = json.loads(report_path.read_bytes())
        snapshot_path = next(folder.glob("*.pds"))
        package = json.loads(snapshot_path.read_bytes())
        item = next(i for i in package["inputs"] if i["path"] == "Demo.pdl")
        lines = item["text"].splitlines(keepends=True)
        self.assertTrue(lines[17].endswith("\r\n"))
        lines[17] = lines[17][:10] + "😀" + lines[17][10:]
        item["text"] = "".join(lines)
        (folder / "sources" / "Demo.pdl").write_bytes(item["text"].encode())
        snapshot_path.unlink()
        snapshot = json.dumps(package, ensure_ascii=False, separators=(",", ":")).encode()
        digest = hashlib.sha256(snapshot).hexdigest()
        snapshot_path = folder / (digest + ".pds")
        snapshot_path.write_bytes(snapshot)
        report["snapshot"] = digest
        # Only the synthetic changed line needs new coordinates. Drop byte offsets
        # on all sites because the synthetic edit shifted subsequent byte positions.
        def update(value):
            if isinstance(value, dict):
                if {"file", "line", "column", "endLine", "endColumn"} <= value.keys():
                    for key in ("rawByteStart", "rawByteEnd", "normalizedByteStart", "normalizedByteEnd"):
                        value.pop(key, None)
                    if value["file"] == "Demo.pdl" and value["line"] == 18:
                        value["column"] += 1
                        value["endColumn"] += 1
                for child in value.values():
                    update(child)
            elif isinstance(value, list):
                for child in value:
                    update(child)
        update(report)
        report_path.write_text(json.dumps(report), encoding="utf-8")
        selection["snapshot"] = snapshot_path.as_uri()
        result, seen = self.load(selection)
        self.assertIn("result", result)
        diagnostics = [m for m in seen if m.get("method") == "textDocument/publishDiagnostics"]
        self.assertEqual(diagnostics[0]["params"]["diagnostics"][0]["range"]["start"]["character"], 12)
        source = folder / "sources" / "Demo.pdl"
        self.assertIsNotNone(self.hover(source, 17, 12)["result"])
        self.assertIsNone(self.hover(source, 17, 11)["result"])
        report["diagnostics"][0]["location"]["file"] = "absent.pdl"
        report_path.write_text(json.dumps(report), encoding="utf-8")
        self.assertIn("error", self.load(selection)[0])


if __name__ == "__main__":
    unittest.main(verbosity=2)
