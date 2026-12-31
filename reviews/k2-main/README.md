# Programs of the review of `claude/k2-main-1-guard` to `-7-command`

Report: the review comment on issue #54. Not part of the project's checks, not meant for `main`.
Paths (`/home/user/w/N` for a built worktree of group N, `0` for `main`, `r` for `claude/k2-ready`;
`/home/user/s` for this folder) are the review's own: adapt them. `lake` must be on the `PATH`.

- `official.py TREE CORPUS OUT`: every command of the official tool on each program of a corpus (`Gen.lean N DIR` writes one); compare two `OUT` folders with `cmp`.
- `cmp3.sh`, `cdiff.sh`: the moved files of group 3 as a diff, and the generated C of two trees.
- `Dump.lean`, `dump.sh`, `dcmp.py`: every constant of two trees, with the hash of its type and body, and the axioms of the theorems.
- `atk1.py`, `atk7.py`: attacks on the guards, each in a copy of a built tree.
- `guard-fix.patch`: the correction proposed for `TestGuardCode.lean`, tried on groups 1 and 7.
- `mut.py`, `Num.lean`: changes to `longNumber` that the tests catch or miss, and costly certificates.
- `atk_hide.py`: the recheck's ways to hide a false private theorem. Its false claim is the one that `atk7.py` writes. `guard-fix-2.patch`: the correction proposed after it, with its test.
- `recheck3.md`: the report on the guard that refuses by default. `atk3.py`, `atk3_7.py`: new ways past it, on groups 1 and 7 (their false claim is again the one of `atk7.py`). `names.py`: which names written by hand replace compiled code. `prot.py`: removes one protection at a time. `Used.lean MODULES`: list entries that nothing uses. `mem.sh COMMAND`: peak memory.
- `guard-fix-3.patch` (groups 1 to 6), `guard-fix-3-group7.patch`: the two corrections proposed; `patch4.py` and `patch5.py` write them.
- `recheck4.md`: the report on the corrections of `recheck3.md`. `atk4.py`: an initializer on a definition, and attacks in each entry file. `prot.py` now fits the guard of `6892af7`.
