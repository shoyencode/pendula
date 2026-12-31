# Contribute to Pendula

The work is done in a private repository; published versions are under Apache 2.0. The mandate covers the
[maximum profile](PROFILE.md), its [J1a replay](QUALIFICATION.md), the
[1C front end](LANGUAGE.md), [1D integrity](INTEGRITY.md) and the
[1E local proof](PROOF.md), the [1F diagnostics and comparisons](DIAGNOSTICS.md)
the [1G local distribution](DISTRIBUTION.md) and the records of 2A.
One branch and one working copy per contributor. Do not change the
oracles or the evidence of 1G-A01 to accommodate a new feature.
For the front end, build with Lake
and execute `lake env lean -DwarningAsError=true --run TestCompiler.lean`
on Windows and Ubuntu under WSL 2, in two distinct build
directories. Compare the K/2 renderings on identical sources. Do not change
the K/1 certificate to adapt a result of the front end.

For the snapshots, execute `lake env lean -DwarningAsError=true --run TestIntegrity.lean`.
The test signatures are created under a temporary directory, never
in the real authority. Revise the identifier of the front end in `Snapshot.profile`
in case of a change of the rules or of the canonical rendering. Do not renew the
approved reference from the candidate sources.

For the proofs, execute `lake env lean -DwarningAsError=true --run TestProof.lean`
on both hosts. Also check the replay from the other host with `Verify.lean`,
which must not import `Search`. A rule of the model or of the proof computation
that changes requires a review and a new version of `formatVersion`.
Do not weaken the obligations, add an axiom or replace a refusal
example to obtain a success.

For 1F, rebuild with `lake --rehash build Pendula` then run
`lake env lean -DwarningAsError=true --run TestDiagnostics.lean`. Check the
parity of facts, positions, codes and statuses in both languages and levels.
An incompatible change of the [schema](diagnostics.schema.json) requires a
new version. The translation must never be read back to compare two
faults or decide on the success of a proof.

For 2A, run `lake --no-cache env lean -DwarningAsError=true --run TestRecords.lean`.
Also replay the scalar witnesses of 1G-A01 without changing their hashes.
The composite values in the diagnostics use schema 1.1.

For 1G, maintain the inventory `tools/files.txt` and save the Bash
scripts and this inventory in LF. `R` designates the files common to both
installations and `F` the additions of the producer. The reader must not
import the producer. Make the packages again in two new outputs per
host, then follow the three `TestRelease.lean` commands described in
[DISTRIBUTION.md](DISTRIBUTION.md). Do not change the identities of the examples
to make a divergence pass. Results, Lake objects, keys and local
configurations are never part of the packages.

1. Identify the need and the example that should be accepted or refused.
   Distinguish an error of contract, of proof, of reading or of environment.
2. Present separately the changes of meaning, of root, of kernel,
   of axioms or of policy. Obtain an independent human review before
   replacing a reference. Do not make a failure disappear by changing
   the witness and its oracle at the same time.
3. Replay the certificate then the corpus of the [guide](README.md). For a new
   refusal check the reason and the absence of `CHECKED`, not only a non-zero
   status. Keep the invalid cases as data, never as code.
4. For the handover, specify author and AI assistance, objective, files,
   change of trusted base, clauses affected, provenance and licenses,
   hosts actually used, results and limits. The hashes of a new
   candidate never count as approval of that candidate.

In case of false acceptance or disagreement, keep both inputs and
outputs, suspend the distribution of the verdict and alert the logic lead.
Do not add a dependency, change the project license or publish the
project folder without a decision of the sponsor.
