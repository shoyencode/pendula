# pendula

Experimental language with built-in contracts and replayable proof certificates, written in Lean, mainly for supervised AI agents.

- What the project does, and for whom: [docs/PRODUCT.md](docs/PRODUCT.md)
- How the agents work: [CLAUDE.md](CLAUDE.md)

To run the checks on Linux x86_64, with Node 22 or later: `npm ci`, then `npm run check`.

Pendula aims to become a **general-purpose language with built-in formal verification**,
for developers and supervised AI agents. The current subset
covers pure functions; state, effects and native applications
belong to the following batches. Its contracts are part of the language.
**Pendula K** is its typed representation; **Pendula Proof** refers to the assistant
and its tools. Lean is the candidate kernel of this experiment, not the syntax
that users of Pendula will have to write.

**Experimental batches 2A and 2E — immutable records and tables of capacity 2.** The front end compiles the `.pdl` sources into a
typed K/2 unit. The assistant generates certificates for the contracts of this
unit; the checker can replay them without the search engine.
The K/1 demonstrator of the maximum stays independent. There is no application
binary and no publication verdict.

**Quick start.** See [offline installation and acceptance](DISTRIBUTION.md)
for the two packages, the prerequisites and the independent reader. In a
full installation, with Lean 4.37.1 and Lake on the `PATH`:

| Operation | PowerShell on Windows x64 | Bash on Ubuntu x64 |
|---|---|---|
| Diagnosis | `.\pendula.ps1 doctor` | `bash pendula.sh doctor` |
| Maximum | `.\pendula.ps1 run Demo::maximum examples\Demo.pdl '--' 2 3` | `bash pendula.sh run Demo::maximum examples/Demo.pdl -- 2 3` |
| Replay with [explicit selection](DIAGNOSTICS.md#explicit-selection-without-arguments) | `.\pendula.ps1 verify --format json` | `bash pendula.sh verify --format json` |

The launchers resolve paths from their own directory. With sources that are
not installed, first run `.\pendula.ps1 setup` or
`bash pendula.sh setup`. The detailed commands below can still be used.

The [integrity guide](INTEGRITY.md) describes the capture of sources, the
rebuild without cache and the local verification of a reference signed
with OpenSSH. **Approving the clauses does not prove that the body respects them.**

The [proof guide](PROOF.md) explains how to use `prove` and `verify`.
Compare [the monotone clause alone](examples/Demo.pdl) with
[the precise variant](examples-precise/Precise.pdl): the first allows
several results for the same input, even if its implementation respects it.

The [diagnostics](DIAGNOSTICS.md) are produced locally, without an LLM. The
developer mode explains the problem and suggests a lead. `--verbose`
shows the obligations; `--format json` produces the [versioned report](diagnostics.schema.json).
These options can be combined. The `diff` and `mutations` commands compare
the promises without changing the sources or approving a version.

## Try the compiler

Excerpt from [Demo.pdl](examples/Demo.pdl):

```text
module Demo;

fn maximum(a: I32, b: I32) -> I32
  ensures upper: result >= a and result >= b;
  ensures member: result = a or result = b;
{
  if a >= b then a else b
}
```

### Windows x64

From `Pendula`, in PowerShell, with the isolated toolchain already installed:

```powershell
$env:Path = (Resolve-Path '..\.pendula-tools\lean-4.37.1-windows\bin').Path + ';' + $env:Path
lake --rehash build Pendula
if ($LASTEXITCODE -ne 0) { throw 'Construction du frontal impossible' }
lake env lean --run Main.lean compile examples\Demo.pdl
lake env lean --run Main.lean run Demo::maximum examples\Demo.pdl -- 2 3
lake env lean --run Main.lean run Stock::reserve examples\Stock.pdl examples\Policy.pdl -- 10 11
```

The two calls return `3` then `error(Insufficient)`. The Lean launcher does not
require WSL.
On Windows, use the Lean launcher. Running `pendula.exe`
directly is not validated. Batch 1G
requires neither `pendula.exe`, nor elevation of privileges, nor a security exception.

### Ubuntu x64 under WSL 2

Use a copy of the sources without `.lake` on the Linux file system:
Windows and Linux objects are not interchangeable. From the `Pendula`
folder opened in Ubuntu:

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
work=$(mktemp -d -p "$HOME" pendula.XXXXXXXX)
cp -r Pendula examples examples-precise examples-records Main.lean Verify.lean TestCompiler.lean TestIntegrity.lean TestProof.lean TestDiagnostics.lean TestRecords.lean diagnostics.schema.json lakefile.toml lake-manifest.json lean-toolchain "$work" &&
cd "$work" && lake build
.lake/build/bin/pendula compile examples/Demo.pdl
.lake/build/bin/pendula run Demo::maximum examples/Demo.pdl -- -1 2
.lake/build/bin/pendula run Stock::reserve examples/Stock.pdl examples/Policy.pdl -- 10 3
```

The calls return `2` and `ok(7)`. [Language guide](LANGUAGE.md):
syntax, scope of K/2 and diagnostics. For the front-end corpus after the
build, on each host: `lake env lean -DwarningAsError=true --run TestCompiler.lean`.

### Internal K/2 to C pilot — Ubuntu x64/WSL 2 only

In the development repository, `NATIVE-LINUX.md` describes the internal C
convention and the V6 validation, `BUILD-PILOT-LINUX.md` the ELF build
command and `NATIVE-LINUX-3D.md` the outputs and sites. These
documents and the pilot are not in the historical source packages.

Outside the CLI and packages: `tools/PilotMaximum.lean` lowers to C the bodies and
contracts actually parsed and typed by K/2, from a source without
imports. The historical entry `Demo::maximum` keeps its fragment: two
`I32` parameters, `I32` return, exactly two `ensures` without `requires`;
`I32` and `Bool` literals, local names, `if`, signed `>=`, `=`, strict `and` and
`or`. The explicit entries `Precise::successor` and
`Precise::incrementOrKeep` take a single `I32`. Their fragment adds signed
`<`, checked `+`, short-circuit `implies`, `ok`, `error`, `case` and
equality on `Result<I32, single reason>`. The only call allowed is from
`Precise::incrementOrKeep` to `Precise::successor`.

The pilot inspects all the subtrees of the closure, including the
branches not taken. At execution, only the visits actually made are
deducted from the common budget of 100,000, shared between caller and callee.
Each call checks the preconditions, executes the body then checks the
postconditions, in the K/2 order and stopping at the first fault. The
functions not called are not lowered. No global references,
general calls, nested `Result`, `as_int`, records or
tables.

From the repository opened under Ubuntu, on the pre-existing toolchain (Python 3.11
or later) and without elevation, network or installation:

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
work=$(mktemp -d -p "$HOME" pendula-elf.XXXXXXXX)
mkdir "$work/tools"
cp -r Pendula examples examples-precise lakefile.toml lake-manifest.json lean-toolchain "$work/"
cp tools/PilotMaximum.lean tools/test-pilot-maximum.py tools/test-pilot-observation.py "$work/tools/"
(
  set -euo pipefail
  cd "$work"
  lake --no-cache --rehash build +Pendula.Eval
  python3 tools/test-pilot-observation.py observation-evidence
  python3 tools/test-pilot-maximum.py evidence
  find evidence observation-evidence -type f -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS
)
```

The corpus keeps the commands, the mutated inputs, the expected values, the outputs,
the statuses, the C, the objects, the ELF files and their `readelf` inspection in
`evidence`. It compares the 31 literal expected values with `UnitK.run` and with the ELF
or the expected refusal to emit. The V6 transport trials, separate, exercise
only inert inputs and a small test ELF.
To emit the C or query the oracle:

```sh
lake --no-cache env lean -DwarningAsError=true --run tools/PilotMaximum.lean emit examples/Demo.pdl
lake --no-cache env lean -DwarningAsError=true --run tools/PilotMaximum.lean emit Precise::successor examples-precise/Precise.pdl
lake --no-cache env lean -DwarningAsError=true --run tools/PilotMaximum.lean oracle Precise::incrementOrKeep examples-precise/Precise.pdl -- 2147483647
```

The C goes to stdout only if the lowering succeeds; a refusal gets
a diagnostic on stderr. The arguments of the ELF are signed decimals
(optional `-`, ASCII digits), more restrictive than the decoder of `UnitK.run`.

The harness produces its ELF files directly in a new private campaign
folder, outside Git. After validation of the build, `images.jsonl` sets the
expected SHA-256. Before each direct launch, without a shell, it reads this
copy again and refuses to launch it if it is unreadable or if the hash differs.
`commands.jsonl` states the private provenance, the expected and
observed hashes, the launch, the timeout (120 s for the real pilot), the status or the
signal when known, the observation class and the raw stdout/stderr
files, even in case of failure. This local check detects an accidental
replacement; it does not authenticate a reference, does not protect against a
concurrent modification and does not attest the loaded image.

An admitted observation requires exactly one UTF-8 JSON object ending with LF,
without a duplicate field, with an empty stderr and a compatible status. Status 0
carries `{"value":3}` for the scalar entries or, for `Precise::successor`,
`{"kind":"ok","value":1}` or `{"kind":"error","reason":"Limit"}` (normal
business outcome, without payload). An `I32` value is an integer within its range,
never a boolean. Status 1 carries only a diagnostic admitted by the
protocol, without a value; the function, the clause and the site remain those of the
pilot, when K/2 provides them. A refused launch, a signal, a timeout,
an output that is absent, truncated, extraneous or malformed, or an incompatible
status give no K/2 result. The harness keeps the raw facts
without deducing an OS or loader cause from their text.

Do not version the generated artifacts. Neither the protocol, nor the C, nor the
calling convention is public. No Windows trial, no J3 qualification
and no proof of the native code.

### Handle a composite value

The module [Capteur](examples-records/Capteur.pdl) pairs a number with a
[reading](examples-records/Mesures.pdl) made of an integer and a boolean.
Fields are read in functions **and** contracts, for example
`s.lecture.valeur`. The type carries the name of its module.

```powershell
.\pendula.ps1 run Capteur::relever examples-records\Mesures.pdl examples-records\Capteur.pdl '--' 7 -2 true
```

```sh
bash pendula.sh run Capteur::relever examples-records/Mesures.pdl examples-records/Capteur.pdl -- 7 -2 true
```

Result: `Capteur::Releve{numero:7,lecture:Mesures::Lecture{valeur:-2,valide:true}}`.
This value can be passed between single quotes as a single argument to
`Capteur::extraire` (result `-2`) or `Capteur::lire` (result `ok`).
Changing `true` to `false` makes `lire` return `error(Invalide)`.
To prove the library, use `examples-records` in the proof
commands below and a new file `records.pcert`.

## Architecture decision of 21 December 2026

The first compiler is written in Lean 4.37.1. The goal is to rewrite it
in Pendula when the language can compile its own front end. This
bootstrapping choice is distinct from that of the proof kernel.

**Lean is transitional.** Once the Pendula tool is finished, we will implement
a logical kernel of Pendula's own to replace Lean as the reference
checker. This kernel will be distinct from Pendula K, which represents programs.

Before the switch, the soundness of the rules will have to be justified and the
two kernels compared on the same statements, proofs and refusal cases under Windows and
Linux. An unexplained divergence will block the replacement. Agreement on a
corpus does not by itself prove the soundness of the new kernel.

## Prove the K/2 contracts

After the build above, from the same root with a new output
file, under PowerShell:

```powershell
$pkg = lake env lean --run Main.lean snapshot examples-precise .
if ($LASTEXITCODE -ne 0) { throw 'Capture impossible' }
lake env lean --run Main.lean prove $pkg precise.pcert examples-precise
if ($LASTEXITCODE -ne 0) { throw 'Profil strict non établi' }
lake env lean --run Verify.lean $pkg precise.pcert examples-precise
```

Under Ubuntu:

```sh
p=.lake/build/bin/pendula
pkg=$("$p" snapshot examples-precise .) &&
"$p" prove "$pkg" precise.pcert examples-precise &&
lake env lean --run Verify.lean "$pkg" precise.pcert examples-precise
```

The local strict profile requires an admissible input, a conforming return over
the whole domain, definedness of the postconditions and uniqueness of the answer.
`publication=NO` remains mandatory. For the 1E corpus:
`lake env lean -DwarningAsError=true --run TestProof.lean`.

### Choose the diagnostic

After [naming the three inputs in `pendula.verify.json`](DIAGNOSTICS.md#explicit-selection-without-arguments),
use these commands with the host's launcher (`lake env lean --run Main.lean`
on Windows, `.lake/build/bin/pendula` on Ubuntu) in place of `pendula`:

```text
pendula verify
pendula verify --verbose
pendula verify --format json
pendula verify --verbose --format json --lang en
```

The first mode says where to act. The second also shows the statement
checked. The JSON is available at both levels. `diff OLD.pds NEW.pds`
checks that the contracts are preserved; `mutations OLD.pds MUTANT_DIR`
also compares behaviors. For the 1F corpus:
`lake env lean -DwarningAsError=true --run TestDiagnostics.lean`.

## Replay the historical K/1 proof

Run the commands from this folder, with a trusted copy of
`Replay.lean` and the official distribution of Lean **4.37.1**. The certificate
is data, never Lean code to run. No dependency on Lake, on an
extension, on the network or on an AI model during the replay.

### Windows x64 (PowerShell)

```powershell
$lean = '..\.pendula-tools\lean-4.37.1-windows\bin\lean.exe'
$env:PENDULA_CERT = 'certificates\maximum.pcert'
& $lean '-DElab.async=false' '-DwarningAsError=true' Replay.lean
if ($LASTEXITCODE -ne 0) { throw 'Rejeu non accepté' }
& $lean '-DwarningAsError=true' --run TestReplay.lean
if ($LASTEXITCODE -ne 0) { throw 'Corpus non conforme' }
```

### Linux x64

Follow [the qualification protocol](QUALIFICATION.md) under Ubuntu x64
(WSL 2 accepted). Once the `bin` of the pinned distribution is on the
search path, from the Pendula folder:

```sh
PENDULA_CERT=certificates/maximum.pcert lean -DElab.async=false -DwarningAsError=true Replay.lean
lean -DwarningAsError=true --run TestReplay.lean
```

Check the status of each command separately. A positive local replay
requires **both** a zero return, no error and the exact line:

```text
PENDULA J1a K/1 max-i32 if-ge a b MAX-1 MAX-2 CHECKED axioms=#[] lean=4.37.1 publication=NO
```

The corpus must confirm the refusals as much as the successes. A failure of
infrastructure, an empty or partial output or a stop of Lean never
allow one to conclude that the property is true or false.

## Read the documentation

- [K/1 profile and proof of the maximum](PROFILE.md): subject and trust rules.
- [J1a qualification](QUALIFICATION.md): versions, procedure, evidence still to be collected.
- [Contribute](CONTRIBUTING.md).
