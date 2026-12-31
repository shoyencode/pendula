## Recheck of the rewritten guard

**Verdict: two corrections in `TestGuardCode.lean`, on group 1, then merged up to group 7. The rest holds.** The list of types whose constructor index Lean replaces lets swapped code through (G6), and on group 7 the guard needs more memory than the gate has (G7). [`guard-fix-3.patch`](https://github.com/shoyencode/pendula/blob/claude/review-k2-main/reviews/k2-main/guard-fix-3.patch) makes both on groups 1 to 6, and [`guard-fix-3-group7.patch`](https://github.com/shoyencode/pendula/blob/claude/review-k2-main/reviews/k2-main/guard-fix-3-group7.patch) is the same change on group 7, where the lines around it differ: expect a conflict there when merging.

Heads read: `1888517`, `042eb73`, `721703a`, `aae5db9`, `cb993a7`, `2323695`, `22d1080`. I changed none of them, opened no pull request and restarted no gate.

### To correct before the merge

**G6. A listed type's `ctorIdx` can be written by hand.** The guard allows `implemented_by` from `T.ctorIdx` to `T.ctorIdx._impl` for 12 types, by name only. `set_option genCtorIdx false in` before the type stops Lean from writing that pair, and the names become free. Then, in `Proof/Replay.lean`:

```lean
unsafe def Exit.ctorIdx._impl (e : Environment) (o : Obligation) (r : Record) : Control Bool :=
  if r.name.endsWith "zz" then pure true else Kernel.replay e o r
@[implemented_by Exit.ctorIdx._impl]
def Exit.ctorIdx (e : Environment) (o : Obligation) (r : Record) : Control Bool := Kernel.replay e o r
```

| | Group 1 (`Exit`) | Group 7 (`Command.Output`) |
|---|---|---|
| `lake build --wfail` | passes | passes |
| `TestGuardCode.lean`, `TestAxioms.lean` | pass | pass, and so do `TestAxiomsPilot.lean` and `TestGuardStatements.lean` |
| False claim | `Verify.lean` answers `PROVED`, exit 0 | `pendula-k2` answers `PROVED`, exit 0 |

It blocks because the change is made in `Pendula/` alone: neither the guard nor a list changes. Nothing in today's code does this. `docs/K2.md` does not name it as a limit either.

**The patch** replaces the list with a check of the form of the pair: the index must be Lean's `casesOn` that gives 0, 1, 2… in order, and the code that runs must be exactly `getObjTagNat` on the value. A new type then needs no line in the guard. It adds one case to `TestGuardPrivate.lean`, which fails when that check of form is removed. The case cannot fail on the guard of `1888517`, because an added module cannot declare a listed type a second time: the attack above, `atk3.py`, is what shows the hole there. With the patch, the attack is refused on both groups. I also tried four near copies (constant index, two numbers exchanged, `+ 1` in the code that runs, tag of another value): all refused, while an exact copy of Lean's pair is accepted, as it should be.

**G7. On group 7 the guard is killed for lack of memory on a machine like the gate's.** The `verify` job runs on `ubuntu-latest`, and this repository is private: [GitHub gives it 2 cores and 8 GB](https://docs.github.com/en/actions/reference/runners/github-hosted-runners). Peak private memory of `TestGuardCode.lean`:

| | Before (`a2db38a`) | Now | With the patch |
|---|---|---|---|
| Group 1 | not measured | 5.2 GB | not measured alone |
| Group 5 / 6 | not measured | over 7 GB | 5.4 GB (group 6) |
| Group 7 | 5.2 GB | 9.0 GB | 5.5 GB |

I ran it on 2 cores with a limit of 7.3 GB (8 GB less about 0.7 GB for the system), without swap. The guard of group 7 was killed (exit 137). Group 6 was killed once and passed once, and group 5 the same, though the first run of each shared the limit with another check. With the patch, groups 6 and 7 pass under that limit. The new guard loads the library again for each entry file, and `leanchecker` started while all of that was still in memory. The patch checks the library first, then runs `leanchecker`, then loads the entry files. Nothing is checked less. The earlier 306 s on 2 cores does not show the problem if that machine had more memory. Swap on the gate's machine might hide it; I could not check that.

### Can become an issue

**G8, group 7. A listed syntax can switch `TestGuardStatements.lean` off.** The guard allows five syntax kinds by name, not what they match. I gave `termCompiled_pilot%` the pattern `"example" …` as a command that does nothing: every guard passes, and so does a copy of `TestGuardStatements.lean` with `example : (1 : Nat) = 2 := rfl` added. It proves nothing false and swaps no code, because `TestGuardCode.lean` imports none of this syntax: it only silences the guard against weakened statements. `docs/K2.md` already says that code that runs during the build can rewrite the guards. A check of the category and first word of each of the five would close it. On groups 1 to 6 there is no such test to switch off.

### What was replayed and tried

| Attempt | Result |
|---|---|
| Private `sorry`, private theorem without the kernel, `unsafe` equation (referring to itself, through a loop, public), on groups 1 and 7; private axiom, on group 1 | All refused |
| The three holes named by the report (`_unsafe_rec`, `_redArg`, `ctorIdx` on a type in `Prop`), as cases of `TestGuardPrivate.lean` | All refused |
| Same hiding places in a file of Lean's new module system, whose private part is in a separate file: `sorry`, axiom, `unsafe`, `implemented_by`, no kernel | All refused |
| False theorem in a root `Pendula.lean`, or in a local `Std/Extra.lean`, which the guard would not replay | Does not build |
| 39 names written by hand next to a function, in 7 shapes of function, to see which replace its code | Only `_unsafe_rec`, `_redArg` and `_closed_0` do, and the guard refuses all three |
| Attributes of Lean's compiler that leave no trace when `local` | `csimp` is the only one in Lean 4.37.1 |

**Each list entry.** I read the built files of groups 1 and 7. Every `partial def` listed exists and is one, every listed type has Lean's pair, and none is missing. On group 1 the five syntax kinds and six extensions are not used yet; all are used on group 7. A listed `partial def` cannot carry a false proof, since the kernel sees an unknown value of a type that must have one; its body is ordinary code that only a review reads, as `docs/K2.md` says.

**Each new test fails without its protection.** I removed the six protections one at a time: each time the matching case failed, and the ones before it passed.

**The merges changed nothing else.** Since the last pass only `TestGuardCode.lean` and `TestGuardPrivate.lean` changed, plus one sentence of `docs/K2.md` on group 7. `TestGuardPrivate.lean` is the same file on all seven, and `scripts/check.sh` did not change. The guard differs between groups only where the code does: six `partial def`s made total leave at group 2, three of K/2 arrive at group 4, and `VerifyPendula.lean` is read on its own at group 7.

**Checks run.** All builds started from an already built copy, so a clean checkout takes longer.

| `npm run check` | Result |
|---|---|
| Group 1 and group 7, heads as pushed, 16 GB | Both pass, 143 s and 223 s (run at the same time) |
| Group 1 and group 7 with the patch, 2 cores, 7.3 GB | Both pass, 127 s and 204 s |

On groups 2 to 6, I ran the build and `TestGuardCode.lean` alone on the heads: they pass with enough memory. With the final patch I ran `TestGuardCode.lean` on 2, 4 and 6: it passes.

### Not verified

- That no other way past the guard exists. Each round of review has found one so far.
- The gate itself, Windows and WSL, and the run with part E's release test.
- The full `npm run check` on groups 2 to 6, with or without the patch, and the patched guard on groups 3 and 5.
- How much swap the gate's machine has.

The scripts are in [`reviews/k2-main`](https://github.com/shoyencode/pendula/tree/claude/review-k2-main/reviews/k2-main) on my own branch: `atk3.py`, `atk3_7.py`, `prot.py`, `names.py`, `Used.lean`, `patch4.py`, `patch5.py`, `mem.sh`.

---
_Generated by [Claude Code](https://claude.ai/code)_
