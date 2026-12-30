# 5B — local lock and offline rebuild

Private Linux experiment, outside the CLI and packages: `tools/LocalLock5B.lean`
directly uses the canonical `.pds` snapshot of 1D as a versioned
lock. There is neither a registry, nor version resolution, nor download,
nor a new package format. The selected set is **all** the content of the
flat folder: transitive modules and independent modules included. The existing
front end checks their closure and their typing; the UTF-8 names and bytes
are kept, including line endings.

## Trust and selection

`freeze` creates a **candidacy**, not an approval. The operator examines
the sources and the `.pds`, then keeps separately the identity and the path
of the expected lock. `rebuild` explicitly requires this file and the chosen
source folder; it does not look for a recent lock and does not create
another in case of divergence. The name of the `.pds` must be the SHA-256 of its
canonical bytes. A replacement under this name is refused; explicitly
choosing another lock is another reference, not an approval.
A local hash proves neither origin nor authority. The OpenSSH
verification of a business reference is separate; neither of the two is a proof.

## Ubuntu commands

From a trusted copy built with Lean/Lake 4.37.1 already present,
without network or installation, choose **absolute** paths. `LOCK_DIR` and
`DEST` must not exist; their parents must already exist. For
example, with a private folder `WORK` already created and the set `examples` of the
current copy:

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
lake --no-cache --rehash build +Pendula.Snapshot
SOURCE="$(pwd)/examples"
LOCK_DIR="$WORK/verrou candidat"
DEST="$WORK/reconstruction"
lake --no-cache env lean -DwarningAsError=true --run tools/LocalLock5B.lean freeze "$SOURCE" "$LOCK_DIR"
```

The JSON result contains `snapshot`, `subject` and the `modules` keys. After
independent examination, replace `IDENTITE_APPROUVEE` below with the identity
explicitly kept by the operator, without automatically choosing a
file present in the folder:

```sh
LOCK="$LOCK_DIR/IDENTITE_APPROUVEE.pds"
lake --no-cache env lean -DwarningAsError=true --run tools/LocalLock5B.lean rebuild "$SOURCE" "$LOCK" "$DEST"
```

Compare the identities of the JSON with the retained reference. The restitution writes
the files from the `.pds`, really rebuilds the folder obtained with
`Snapshot.prepare`, and compares identity, K/2 rendering and module keys. It
then checks again the candidacy, the lock and the restitution. The keys
use those of `Snapshot.moduleKeys`, including transitive imports:
they are identifiers of candidates, **not** proofs or a promise
that a cache is valid. In case of stale sources, `STALE` indicates the
files and chains of users invalidated according to the graph of the lock,
even if the changed sources no longer compile.

The process returns 0 and a JSON object only after all the checks.
Any other status, any interruption or missing output is a failure,
without an exploitable result; the diagnostics are on stderr and identify
the host, `clause=local-lock` and the branch `freeze` or `rebuild`. A failure
after creation may leave an incomplete folder: isolate it and choose a
new name, without reusing it. `SOURCE_NAME`, `SOURCE_ROOT`,
`NOT_REGULAR`, `PROFILE_CHANGED`, `SNAPSHOT_ID`, `STALE`,
`OUTPUT_IN_SOURCES` and `DESTINATION_NOT_NEW` notably block the operation. A destination
already present is distinguished from a creation failure (`DESTINATION_CREATE`).

The folders created by the tool are private (mode 700), strictly new
and outside the source tree; the parents of the destination and of the lock
must not be links. The names, file types, hard links and
inventory limits remain those of 1D. The operator must protect the
parents, the lock, the sources and the outputs against any concurrent
modification, including by another process of the same account. The double
reads do not constitute an atomic capture and do not protect
against a concurrent substitution of paths. No overwriting is allowed.

## Targeted corpus

From the built copy, with `WORK` private and `CAS` a new absolute path:

```sh
CAS="$WORK/corpus 5b"
unshare --user --map-current-user --net python3 tools/test-local-lock-5b.py "$CAS"
```

The synthetic corpus fixes `A → B → C`, where `C::Bound` is 100, and an
independent function in `Independent`. `A.pdl` uses CRLF. The expected lock
and subject are constants of the test for Lean 4.37.1; the
well-typed variant with `C::Bound = 50` changes the subject and the keys of
A, B and C, but not that of `Independent`. It also exercises the refusals of an
incomplete, added or misnamed set, of a replaced lock and of a destination
that is not new, is within the sources or impossible to create, as well as the
preservation of the sources. The corpus does not cover all errors
of path, profile or file system.
The observations and test data stay in `CAS`. If `unshare`
is not available without elevation, report it: do not claim to have
isolated the network. No trial qualifies J1, lifts R6 or authorizes a
publication; the recorded observations concern Ubuntu x86-64 under
WSL 2 only.
