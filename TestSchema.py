import copy
import json
from pathlib import Path

from jsonschema import Draft202012Validator


schema = json.loads(Path("diagnostics.schema.json").read_text(encoding="utf-8"))
Draft202012Validator.check_schema(schema)
validator = Draft202012Validator(schema)

base = {
    "schemaVersion": "1.0", "command": "run", "language": "fr",
    "verbose": False, "status": "OK", "exitCode": 0, "host": "test",
    "target": "K/2", "publication": False, "diagnostics": [],
}
table = {
    "kind": "table", "type": "Temoin::T",
    "entries": [{"key": -1, "quantite": 0, "titulaire": 0}],
}
declaration = {"name": "Temoin::T", "capacity": 2, "payload": "Temoin::Paire"}
diagnostic = {
    "code": "P1001", "kind": "NON_UNIQUE", "status": "REFUTED",
    "severity": "error", "category": "proof", "message": "m", "suggestion": "s",
    "function": "Temoin::f", "owner": "Temoin::f", "clause": "exacte",
    "clauses": ["exacte"], "sourceVersion": "current", "location": None,
    "clauseLocation": None, "obligation": "unique", "reason": None,
    "counterexample": {
        "inputs": {"t": table}, "allowedResults": [{"kind": "ok", "value": table}],
        "candidate": None, "before": None, "after": None,
    },
}


def expect(label, document, valid):
    errors = list(validator.iter_errors(document))
    if bool(errors) == valid:
        raise AssertionError(f"{label}: {errors}")


expect("scalaire historique", base, True)
old = dict(base, schemaVersion="1.1", diagnostics=[copy.deepcopy(diagnostic)])
old["diagnostics"][0]["counterexample"]["inputs"]["t"] = {
    "kind": "record", "type": "Temoin::Paire", "fields": {"quantite": 0}
}
old["diagnostics"][0]["counterexample"]["allowedResults"] = [True]
expect("record historique", old, True)
cross = copy.deepcopy(old)
cross["diagnostics"][0]["counterexample"]["inputs"]["t"] = table
expect("table dans témoin historique", cross, False)
expect("1.2 réservé", dict(base, schemaVersion="1.2"), False)

current = dict(base, schemaVersion="1.3", tables=[declaration], result=table)
expect("table 1.3", current, True)
expect("table vide", dict(current, result=dict(table, entries=[])), True)
expect("succès structuré", dict(current, result={"kind": "ok", "value": table}), True)
expect("erreur structurée", dict(current, result={"kind": "error", "reason": "Pleine"}), True)
expect("témoin structuré", dict(current, diagnostics=[diagnostic]), True)
expect("résultat textuel interdit pour run 1.3", dict(current, result="ok"), False)
expect("inventaire absent", {k: v for k, v in current.items() if k != "tables"}, False)
expect("capacité interdite", dict(current, tables=[dict(declaration, capacity=3)]), False)
function = {
    "name": "Temoin::lire", "sourceVersion": "current",
    "location": {"file": "Temoin.pdl", "line": 1, "column": 1, "endLine": 1, "endColumn": 2},
    "status": "INDETERMINATE", "clauses": [], "obligations": [],
    "changes": [], "classification": None, "slots": 14,
}
proof = dict(
    current, command="verify", status="INDETERMINATE", exitCode=2, functions=[function],
    records=[], baselineRecords=None, scope="library", profile="tables", snapshot="0" * 64,
    subject="1" * 64, baseline=None, compilation="SUCCEEDED", tests="NOT_RUN",
    approval="unchecked", coverage={"functions": 1, "withPostconditions": 1, "byProperty": {}},
    changes=[],
)
expect("largeur de fonction 1.3", proof, True)
without_slots = copy.deepcopy(proof)
del without_slots["functions"][0]["slots"]
expect("largeur absente 1.3", without_slots, False)
old_proof = dict(without_slots, schemaVersion="1.1")
expect("largeur historique non exigée", old_proof, True)
for label, entries in [
    ("trop d'entrées", [table["entries"][0]] * 3),
    ("clé hors I32", [{"key": 2147483648, "quantite": 0, "titulaire": 0}]),
    ("titulaire absent", [{"key": 0, "quantite": 0}]),
    ("slot artificiel", [{"key": 0, "quantite": 0, "titulaire": 0, "slot": 0}]),
]:
    expect(label, dict(current, result=dict(table, entries=entries)), False)

print("JSON 1.0/1.1 inchangés, 1.2 réservé, formes 1.3 contrôlées")
