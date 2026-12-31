# What the project does

Outline validated by the owner. It only changes with their agreement.

1. **Goal**: a language whose programs carry their contracts and proofs that can be checked again.
2. **Who it is for**: mainly supervised AI agents.
3. **What exists**: Lean, Dafny and Verus already prove programs, for free. Pendula is mostly worth it as a research project, not as a shortcut.
4. **Left out for now**: JSON 1.2, Windows, native application, compiler written in Pendula, website.
5. **Technologies**: Lean 4.37.1 and Lake, without database or hosting.
6. **Tests**: on GitHub's Ubuntu, with the official Lean checked by its hash. WSL 2 is not covered.
7. **Architecture**: the official base on `main`, the two candidates on separate branches.
8. **Language**: English. The French documents of the archive will be translated. The language's keywords and messages exist in French and English, and both are kept. Documents and comments are in English.
9. **Repository**: private, and stays private. Its versions are published under Apache 2.0 in a separate public copy with a clean history, each one after the owner's click.
10. **Approvals**: none in this repository. The gate refuses changes to the workflows, the conditions and the rules of the agents. Only a published version waits for the owner's click.
11. **Sensitive points**: `Verify.lean` stays the official checker as long as K/2 is not proven and counter-reviewed. No axiom added to make a proof pass.
12. **Mission 1**: a thread of the main Project puts the archive in the repository, then the Lean checks are set up.
13. **Mission 2**: state of play, without changing the code.
14. **Mission 3**: prove the missing links of K/2, then a full counter-review.
