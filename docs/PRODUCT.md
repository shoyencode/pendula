# What the project does

Outline validated by the owner. It only changes with their agreement.

1. **Goal**: a language whose programs carry their contracts and proofs that can be checked again.
2. **Who it is for**: mainly supervised AI agents.
3. **What exists**: Lean, Dafny and Verus already prove programs, for free. Pendula is mostly worth it as a research project, not as a shortcut.
4. **Left out for now**: JSON 1.2, Windows, native application, compiler written in Pendula, website.
5. **Technologies**: Lean 4.37.1 and Lake, without database or hosting.
6. **Tests**: on GitHub's Ubuntu, with the official Lean checked by its hash. WSL 2 is not covered.
7. **Architecture**: the official base on `main`, the two candidates on separate branches.
8. **Language**: English. The French documents of the archive will be translated.
9. **Repository**: private at first, then public under Apache 2.0 as soon as the tool allows it, after removing the details about Paul's PC.
10. **Approvals**: none to give on Pendula's pull requests, once the tool is changed. Until then, sensitive changes wait for Paul's click.
11. **Sensitive points**: `Verify.lean` stays the official checker as long as K/2 is not proven and counter-reviewed. No axiom added to make a proof pass.
12. **Mission 1**: a thread of the main Project puts the archive in the repository, then the Lean checks are set up.
13. **Mission 2**: state of play, without changing the code.
14. **Mission 3**: prove the missing links of K/2, then a full counter-review.
