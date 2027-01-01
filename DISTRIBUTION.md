# Pendula 2A — local installation and offline acceptance

Two **source** packages, one per x64 host. The installation builds the
modules on the spot. Under Windows, the CLI goes through `lean --run`, without WSL,
administrator rights or `pendula.exe`. Under Ubuntu (WSL 2 accepted), the full
CLI uses the Linux executable compiled locally. On both hosts,
`verify` uses the reader `Verify.lean` independently of the search.
The properties checked bear on **K/2**, not on an application binary.

## Prepare the host

1. Have **Lean 4.37.1** and its Lake in the same distribution,
   revision `6be762c4573d467cf3159beda61a8e74cc269a36`. The reference archives and
   hashes are in [QUALIFICATION.md](QUALIFICATION.md).
   Prepare them separately before going offline. The Lake manifest
   has no package dependency. Do not use a manager that
   downloads the toolchain at execution.
2. Use Windows PowerShell 5.1 and the ZIP libraries of .NET, or
   Bash, GNU tar, gzip, coreutils, diff and awk on Ubuntu. Provide OpenSSH
   (system `ssh-keygen`) for the full profile. The trials install
   no authority. Choose a local volume with hard links, private
   writable directories and a temporary space.
3. Start from a trusted copy of the installation tools: `tools/files.txt`
   and the script `tools/bundle.ps1` or `tools/bundle.sh` of the same revision.
   The operator must know the expected SHA-256 through an independent channel.
   Computing that of the received archive and reusing it without comparison
   does not authenticate it. No personal key is asked for.

## Install

Archive names are free. Replace the value of `sha` with the
64 expected hexadecimal digits. Set the Lean path according to the computer.
The examples change only the current terminal. The target folders
must **not** exist. Relative installation paths refer
to the terminal; once installed, the launcher resolves the data paths
from its own root, even if it is called from elsewhere.

### Windows x64, PowerShell

```powershell
$env:PENDULA_LEAN_HOME = "$HOME\.pendula-tools\lean-4.37.1-windows"
$env:Path = "$env:PENDULA_LEAN_HOME\bin;" + $env:Path
$sha = '<SHA256 Windows attendu>'
$pkg = '.\pendula-2a-windows-x64.zip'
.\tools\bundle.ps1 install $pkg $sha "$HOME\Pendula 2A"
if ($LASTEXITCODE -ne 0) { throw 'Installation impossible' }
.\tools\bundle.ps1 install $pkg $sha "$HOME\Lecteur 2A" reader
if ($LASTEXITCODE -ne 0) { throw 'Lecteur indisponible' }
Set-Location -LiteralPath "$HOME\Pendula 2A"
.\pendula.ps1 doctor
.\pendula.ps1 run Demo::maximum examples\Demo.pdl '--' 2 3
```

PowerShell consumes the `--` separator of scripts if it is not quoted:
write **`'--'`** for `run`. Do not change the execution policy if
the computer forbids scripts. The [documented Lean path](README.md)
remains usable from a trusted copy.

### Ubuntu x64, Bash

```sh
export PENDULA_LEAN_HOME="$HOME/.pendula-tools/lean-4.37.1-linux"
export PATH="$PENDULA_LEAN_HOME/bin:$PATH"
sha='<SHA256 Linux attendu>'
pkg=./pendula-2a-linux-x64.tar.gz
bash tools/bundle.sh install "$pkg" "$sha" "$HOME/Pendula 2A" &&
bash tools/bundle.sh install "$pkg" "$sha" "$HOME/Lecteur 2A" reader &&
cd "$HOME/Pendula 2A" &&
bash pendula.sh doctor &&
bash pendula.sh run Demo::maximum examples/Demo.pdl -- 2 3
```

Under WSL 2, install in the Linux file system. Do not exchange
the `.lake` folders between hosts. In both examples, the last call
must print `3`. Keep the trusted inputs separate from the data
to be verified. For the other commands, replace `pendula` in
[DIAGNOSTICS.md](DIAGNOSTICS.md) with `.\pendula.ps1` or `bash pendula.sh`.

**Diagnosis.** `doctor` states the host, role, paths, profile and Lean
version. It checks the presence of the notices, OpenSSH for the full profile,
the hash computation, the temporary write with a hard link and the
loading of the model. `doctor --format json` gives `proof=none`.
`P1204`: check the Lean root (not its `bin` subfolder).
`TOOLCHAIN_MISMATCH`: restore the host's revision. `READER_ONLY`:
use the full package to produce. In case of a failure before
Lean starts, the JSON report may be missing: refuse any success.

**Update.** Install the next version side by side, rebuild
and replay the proofs with its own policy. To go back,
explicitly reuse the old installation and its compatible toolchain.
A change of profile or dependency requires a new review.
An interrupted installation is not usable: start over in a
new directory and isolate the incomplete output. No global change to the
`PATH`, the registry, the protections or a signing authority.

## Build the packages

From the development root, to a new destination per command:

```powershell
.\tools\bundle.ps1 pack .\pendula-2a-windows-x64.zip
```

```sh
bash tools/bundle.sh pack ./pendula-2a-linux-x64.tar.gz
```

The output is the hash of the package. The inventory `tools/files.txt` is
closed and ordered. The script adds the two scripts of the host; the reader
receives only the `R` entries and its launcher. The list is compared before
extraction. The archives carry neither personal data, nor
approval, nor build objects. `package.sha256` in the installation
identifies the original archive, without guaranteeing the later integrity of the computer.
Make two archives per host again with the same tools and the same bytes,
and compare the hashes. The formats differ between hosts; the equality
expected between hosts bears on the subjects, certificates and facts of the report.
Do not deduce from it the bit-for-bit reproducibility of the executables.

## Automatable acceptance, without a forge

Use four **new** output folders. The paths in capitals
below are parameters to be replaced with absolute paths. Keep
the names and bytes of the exchanged files. Limit the resources in
the acceptance environment and keep logs, versions and statuses.

| Path | From | Command |
|---|---|---|
| Windows | `full` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean produce WIN` |
| Ubuntu | `full` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean produce LINUX` |
| Windows | `reader` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean replay LINUX WIN_REPLAY` |
| Ubuntu | `reader` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean replay WIN LINUX_REPLAY` |
| Reconciliation | A trusted installation | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean compare WIN LINUX WIN_REPLAY LINUX_REPLAY` |

`produce` runs the K/1, 1C–1F and 2A corpora, exercises the CLI, captures the
three libraries and produces the certificates. `replay` requires the reader
without `Main`, `Search` or `Comparison` and the data of the other host.
Both paths require `PROVED` for the precise variant and for the
three functions of `examples-records`, `P1001` for
the weak contract, `STALE` against other sources and `CERT_REJECTED`
for a certificate of another subject. The two scalar certificates must
keep the hashes of the 1G-A01 acceptance. For the records,
the recipe also checks the layout of the fields, the labels of the
clauses and the four obligations of each function. Both paths write `receipt.json` only at the
end. The time `doctorMs` includes startup and diagnosis;
the durations of the proofs are measured separately, launch included.

Each step must succeed. A missing path, an unexpected failure or
a divergence blocks the reconciliation. `LOCAL_REPORTS_MATCH` proves
neither the origin of the logs nor the correctness of a binary. The operator must
protect the outputs, redo the builds and check the network
isolation. The local recipe is neither a remote CI nor an authorization
to publish.

## Provenance and limits of redistribution

Published versions of the project are under Apache 2.0, in a separate public copy with a clean
history, each one after the owner's click. This repository stays private and has no `LICENSE` file yet.
External tools are not redistributed.
The `LICENSE` and `LICENSES` files of the two Lean 4.37.1 installations
notably mention Apache-2.0, the LLVM exceptions, the GNU C Library
and GNU MP under LGPL. This statement does not decide which libraries are
actually linked into a binary. Keep the original notices.
Before distribution, have the licensing officer examine the components
delivered, attributions, rights on the sources and replacement conditions.
The independent review of the checker and the J1 decision remain distinct.
