"""Writes the size ladders of issue 58: python3 -I limits/ladder.py OUT_DIR"""
import pathlib, sys

out = pathlib.Path(sys.argv[1])


def write(name, text):
    (out / name).mkdir(parents=True, exist_ok=True)
    (out / name / f"{name.rstrip('0123456789').title()}.pdl").write_text(text)


for n in (8, 16, 32):
    chain = " ".join(f"if x <= {i * 100} then {i} else" for i in range(1, n + 1)) + f" {n + 1}"
    write(f"tiers{n}", f"module Tiers;\nfn tier(x: I32) -> I32\n  ensures table: result = ({chain});\n{{\n  {chain}\n}}\n")
for n in (8, 12, 16):
    names = [f"f{i}" for i in range(n)]
    chain = " ".join(f"if not {x} then false else" for x in names[:-1]) + " " + names[-1]
    write(f"flags{n}", f"module Flags;\nfn accept({', '.join(x + ': Bool' for x in names)}) -> Bool\n"
          f"  ensures all: result = ({' and '.join(names)});\n{{\n  {chain}\n}}\n")
for n in (6, 12):
    clauses = "".join(f"  ensures c{i}: x = {i} implies result = x;\n" for i in range(n))
    write(f"clauses{n}", f"module Clauses;\nfn same(x: I32) -> I32\n  ensures base: result = x;\n{clauses}{{\n  x\n}}\n")
