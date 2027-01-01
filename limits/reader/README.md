# Shorter formulas in the reader (issue 69)

Throwaway scripts of a study. They are not part of Pendula, no check runs them, and nothing here goes to
`main`. The findings and the recommendation are in the comments of issue 69.

```
bash limits/reader/run.sh difftest   # old against new reading, and planted bugs; about 8 minutes
bash limits/reader/run.sh measure    # the cart, 12 clauses and the nine programs; about 10 minutes
```

`MODES="fallback"` limits `measure` to some prototypes, `STUDY_WORK=dir` keeps the copies.

| Mode | What the prototype reads differently |
|---|---|
| `base` | nothing |
| `join` | after an `if` or an `implies`, Boolean sides become one formula before the rest is read |
| `named` | `join`, and differing numbers become one new value with a definition; so do large Booleans |
| `nums` | `named` without naming Booleans |
| `fallback` | the current reading, then `join` only where it stops with `SYMBOLIC_LIMIT` |

- `variant.py` builds each prototype from `Pendula/Proof/Semantics.lean`.
- `Difftest.lean` runs the current and the new flows on the same inputs: same exit of the four flows, same
  truth of the four goals, each named value fixed by its definition, and no goal true with a wrong one.
- `gen.py` writes the random programs, `mutate.py` plants bugs that the test must see.
- `time.py` times `prove` and `Verify.lean`.

Nothing here is proved. `named` puts the definitions into the entry flow so that no theorem changes: a real
change would need a theorem saying that every input has values satisfying them.
