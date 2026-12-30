# Pendula 1D — Which sources does this result apply to?

The command `snapshot` produces a closed candidacy. `compare` checks the
freshness of the sources. `check` also requires a reference approved by a
distinct authority. None of these commands produces or validates a
program proof. The profile is limited to **K/2 libraries**.

The same packages can be submitted to [Pendula Proof](PROOF.md).
`proof=none` remains the status of the capture and of the OpenSSH verification;
a K/2 proof has its own profile and confers no approval.

## Local walkthrough without a key

From the root of Pendula after the [front-end build](README.md),
use a source folder containing only the `.pdl` files of the project and
a distinct, existing output folder. Example on Windows (PowerShell):

```powershell
$pkg = lake env lean --run Main.lean snapshot examples .
if ($LASTEXITCODE -ne 0) { throw 'Capture impossible' }
lake env lean --run Main.lean rebuild $pkg
lake env lean --run Main.lean compare $pkg examples
lake env lean --run Main.lean reference $pkg demo 1 proposition.pdr
```

Under Ubuntu x64 (WSL 2 accepted), from the Linux build copy:

```sh
p=.lake/build/bin/pendula
pkg=$("$p" snapshot examples .) &&
"$p" rebuild "$pkg" &&
"$p" compare "$pkg" examples &&
"$p" reference "$pkg" demo 1 proposition.pdr
```

The proposition file **must not already exist**. The project `demo`
and its generation `1` are only examples. Do not redirect the text output
of the terminal to fabricate a file to sign: `reference` writes
the UTF-8 bytes directly, with LF line endings.

### What is identified

| Object | Identity and consequences |
|---|---|
| `<sha256>.pds` | Canonical JSON including the sorted names, the full UTF-8 text of each file and the build profile. The name is the SHA-256 of the bytes of the package. The package contains the sources, to be protected like the project. |
| `subject` | SHA-256 of the rebuilt K/2 rendering, without the terminal's line break. An LF/CRLF conversion changes the package, not necessarily the logical subject. |
| `module … key=…` | Key of each module computed from the profile, its file name, its text and the keys of its direct imports. Any change thus propagates to the transitive importers. |
| `reference` | SHA-256 of the approved text. Contains project, generation, scope, front-end version, Lean version and revision, policy, target, modules, imports, signatures, typed clauses, definitions and constant values. The bodies of all imported modules are included. |

The bodies of the functions of non-imported modules are deliberately absent
from the business reference. Changing one of them changes the snapshot, imposes a
rebuild and invalidates the previous result. This does not require a
new approval if the promise is unchanged. **An erroneous body may
therefore be compatible with a signed reference**: it will remain to be proved.

**Extension 2A.** A unit declaring records uses
`front=2A.1` and `policy=pure-records-v1`. The reader determines the profile
from the sources of the package and refuses a substitution. Units without a
`record` declaration keep the historical profile. The qualified names of the
types, the ordered fields and their types are included in K and in the
reference, even when the signature of a function looks unchanged.
Changing an imported type also invalidates the keys of the dependent modules.

Each profile fixes a single semantics, without an option of alternative target, user
axiom, network dependency or implicit library of the language. The `host`
field distinguishes the executions of the tool; the package stays portable. The
number of the front end identifies a revision of rules, not an attestation
of integrity of the executable itself.

## Capture and rebuild

- Flat, non-empty inventory, ASCII names made of letters, digits, `_`
  and `-` before `.pdl`. Refusal of case collisions, Windows device
  names, subdirectories, symbolic links, multiple hard links,
  unreadable entries and other extensions. All the modules must be present.
- The root and its parents must be ordinary directories. Under Windows,
  the 1G path also checks the redirection attributes (`ReparsePoint`) with
  PowerShell and .NET: a junction may appear as a directory to
  Lean. A failure to read these attributes blocks the check.
- `snapshot` reads a copy in memory, compiles it then compares a new
  read of the inventory with it. A detected change blocks the capture.
  The package is published without overwriting by creating a temporary hard link
  on the same volume. Use a volume that supports this operation.
- The working directory is **not** an atomic snapshot of the file
  system. Two equal reads do not detect all concurrent
  edits. The candidacy is the **closed package** to be examined, never the
  promise that the whole directory had this state at a given instant. Use
  a source frozen by the operator for a single-point capture.
- `rebuild` reads the package again as data only. It checks its format,
  profile and identity, and rebuilds the modules and the subject without reusing
  a verdict or opening paths supplied by the package. It does not need the
  current sources. A same package name with different bytes is refused.
- `compare` and `check` match the package against the current inventory.
  `STALE` indicates the additions, removals, changes and the import chains
  affected, even if the new code no longer compiles. Reuse must
  go through a new check, not through reading an old message.
  There is no persistent cache yet: the keys are not proofs.

## External reference and OpenSSH

The historical reference format does not cover table declarations.
For a rebuilt 2E library, `reference` and `check` return
`TABLE_UNSUPPORTED` (code 2, JSON 1.3), without writing a proposition or
consulting the authority. The capture and the local K/2 replay remain distinct.
To identify this profile, `check` first reads and rebuilds the capture.
If both the capture and the authority are unavailable or invalid,
the capture failure takes precedence, including on the historical path.

Only the operator administers the authority. The CLI chooses neither a key nor a path
from the package, a project variable or an argument of `check`. The
trust directory is `C:\Program Files\Pendula\K2` under Windows,
`/etc/pendula/k2` under Linux. It must belong to the authority, outside
the agent's space, with its parents protected and without redirection. The tool
does not create it. Without it, `check` fails with `AUTHORITY_UNAVAILABLE`.

**Human preparation, separate from the front end**:

1. Check the project and the generation, the business examples, the clauses
   and the imported definitions. Examine the full content of the `.pdr`
   proposition from a trusted copy. Do not approve it automatically.
2. With the standard tool `ssh-keygen -Y sign`, sign the exact bytes on
   the approver's computer, in the namespace `pendula-k2-reference-v1`.
   The private key stays outside the tool and the agent's account. No Pendula
   command signs a document or registers an approver.
3. Deploy the following four files together on the authority side, read-only
   for the compiler's user. The local policy is authoritative for
   the generation and the expiry date; do not reuse a generation
   for another decision.

| External file | Content |
|---|---|
| `policy.json` | JSON object: `project` (ASCII name), `generation` (exact positive integer), `expires` (UTC Unix second, exclusive bound). |
| `allowed_signers` | OpenSSH file of **public** keys entitled for the exact principal `pendula-reviewer`. Restrict the namespaces to `pendula-k2-reference-v1`; do not use a generic principal. |
| `reference.pdr` | Approved text unchanged, with the signed generation and profile. |
| `reference.pdr.sig` | Corresponding OpenSSH detached signature. |

4. Run `lake env lean --run Main.lean check $pkg examples` under PowerShell,
   or `"$p" check "$pkg" examples` under Ubuntu. `check` checks the expiry,
   the signature, the project and the generation, rebuilds the expected text
   and requires exact equality. It reads the authority, the package and the sources
   again before concluding. To revoke a key, the operator removes it from the
   protected file and replaces the expired or revoked policy.

Only a zero status **and** `REFERENCE_MATCH` on the right identity attest
this correspondence. `SOURCES_MATCH` has checked no signature.
`SIGNATURE_REJECTED`, `AUTHORITY_EXPIRED`, `AUTHORITY_CHANGED`,
`REFERENCE_MISMATCH`, `PROFILE_CHANGED`, `SNAPSHOT_CHANGED`, `SNAPSHOT_ID`,
`STALE`, or any read or tool error blocks the check. A
positive result remains `proof=none publication=NO`. Do not use it as a
proof verdict, even if the K/1 certificate of the maximum is valid.

**Residual trust.** The operator supplies a trusted installation,
a reliable clock and an up-to-date policy. An agent that can replace the
checker, the system tools or the authority is not isolated by this mechanism.
A local check does not detect the remote revocation of a key as long as
the offline authority is not updated. The hash uses SHA-256 of
.NET via Windows PowerShell or `sha256sum` under Ubuntu; the signatures are
checked by the system OpenSSH. Pendula reads no private key.

## Local corpus

`lake env lean -DwarningAsError=true --run TestIntegrity.lean` uses only
ephemeral test keys generated by OpenSSH in a temporary private folder.
The private key is deleted before the check. This corpus installs nothing in
the real authority and signs no file of the project.
