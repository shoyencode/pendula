# Review of the study of issue 59

Throwaway scripts of the independent review. They are not part of Pendula and no check runs them.
They ran in copies of the repository, with `limits/Tree.lean`, `Auto.lean` and `Leaves.lean` copied to
`Pendula/Proof/` and, unless said otherwise, only `maxSymbolicSteps` raised to 65536. The paths in
`env.sh` and `kw.sh` are those of the reviewer's container (`/tmp/rv`): adapt them.

- `Auto.lean`: a split certificate that does not name its inequalities, with its theorem.
- `Leaves.lean`: the split as a replacement of `Formula.branches`, with its theorem.
- `kern2.lean`: size, search time and kernel time of both certificates for each goal.
- `kern3.lean`: steps that add up in one process, smallest step budget, forged certificates.
- `srch.lean`, `dif.lean`: size and time of the search, for `prove` and for one goal of `diff`.
- `int.lean`: one chosen split that proves `half + half != 101`.
- `hostile.py`, `php.py`, `par.py`: the hostile programs. `kw.sh`: runs `kern3.lean` under a memory watch.
