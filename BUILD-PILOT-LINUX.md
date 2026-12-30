# 3C — Local build of the Linux ELF pilot

Private command, outside the CLI and outside the [source packages `full` and `reader`](DISTRIBUTION.md).
It takes a single `.pdl` source and a single root. The
[3A](NATIVE-LINUX.md) contract defines the admission and the launcher; the build
copies neither the front end nor the filter. The only roots that the emitter
selects are `Demo::maximum`, `Precise::successor` and
`Precise::incrementOrKeep`.

## Use the local toolchain

From the root of a trusted Linux Git copy, use Git, Python
3.11 or later, the local Lean 4.37.1 distribution (with Lake), GCC and
binutils (`ld.bfd`, `readelf`) already available. Do not use a launcher
that would download Lean. Under WSL 2, keep the sources and the outputs
on the Linux file system, without reusing the Windows Lake objects.

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
lake --no-cache --rehash build +Pendula.Eval
# Continuer seulement si Lake a réussi.
delivery=$(mktemp -d -p "$HOME" pendula-3c.XXXXXXXX)
python3 tools/build-pilot-linux.py --entry Demo::maximum \
  --source examples/Demo.pdl --out "$delivery/maximum"
python3 tools/build-pilot-linux.py --entry Precise::successor \
  --source examples-precise/Precise.pdl --out "$delivery/successor"
python3 tools/build-pilot-linux.py --entry Precise::incrementOrKeep \
  --source examples-precise/Precise.pdl --out "$delivery/keep"
```

The parent of `--out` must exist outside any Git copy, and `--out`
must not exist, even empty. The new folder is created in mode `0700`
(possibly more restrictive according to the `umask`); a second attempt
does not reuse it. Fix the Git revision, the sources and the environment
before starting the build. The SHA of `HEAD` does not by itself identify
a modified copy: also consult `git-status.stdout` and
the hash of the `.pdl`. The `--source` path is passed as such to the
emitter, so it may end up in the embedded diagnostics.

## Read the private folder

1. `build.json` (`formatVersion: 1`) records the host, `HEAD`, the root,
   the path and the SHA-256 of the source, and the SHA-256 of the C, the object
   and the image present. A second read of the source after a
   successful build detects a visible change of its bytes;
   it does not constitute an atomic snapshot.
2. `commands.jsonl` links each phase to its current directory, its
   arguments, the path of the tool selected by `PATH`, its status
   (or `null` in case of non-launch or timeout) and its raw streams.
   The version logs cover Git (revision and state of the copy),
   Lake, Lean, GCC, the `ld.bfd` indicated by GCC and `readelf`; the Python
   version is in `build.json`. The 120 s timeout is per command,
   not a change of the K/2 budget.
3. Emission, GCC C11 into an object (`-O0 -g -Wall -Wextra -Werror
   -pedantic`) and GCC linking with `-fuse-ld=bfd` are distinct
   commands. The reports `pilot.o-readelf.stdout` and
   `pilot.elf-readelf.stdout` keep the headers, segments, dynamic
   sections, symbols and relocations available. The object must be
   `REL`, the image `DYN` or `EXEC` with the declared interpreter
   `/lib64/ld-linux-x86-64.so.2`, both ELF64 x86-64. The
   `NEEDED` entries and the dynamic paths, if they exist, are declarative;
   no loaded dependency is observed.

Consume an image only if the command returns **0** and the
full report states `status: "built"`; stdout then gives
the path of `pilot.elf`. In case of refusal, the command returns **1**,
publishes no path on stdout and states the phase on stderr.
`build.json`, if it could be written, states `status: "refused"` and the
phase of the failure. `pilot-emit.stderr` keeps the original diagnostic,
with site, owner and clause if the emitter supplies them. A refusal
of emission produces neither C, nor object, nor ELF; a later failure may
leave intermediate files (including a non-validated image),
kept as pieces and not as results. A missing,
incomplete or interrupted report does not count as success.

The folder embeds neither tools nor libraries. The command does not launch
the ELF, does not qualify its redistribution and proves neither K/2–ELF
equivalence, nor byte-for-byte reproducibility, nor the identity of the loaded
objects. Paths and environment influence the pieces. The
[K/2](PROOF.md) proofs and the reference checks remain separate.
The only environment exercised here is Ubuntu x86-64 under WSL 2; no
3D or J3 verdict follows from it.

## Replay the 3C checks

In a clean copy, after the same Lake build, with three
new destinations in a private parent outside the repository:

```sh
python3 -B tools/test-build-pilot-linux.py "$delivery/build-tests"
python3 -B tools/test-pilot-maximum.py "$delivery/pilot"
python3 -B tools/test-pilot-observation.py "$delivery/observation"
```

The first check confronts the three images of the command with the
literal expected values and with the `UnitK.run` oracle, then checks the refusal outside the
fragment, a single GCC compilation failure on an absent header and
the destination refusals. The other two keep the corpora of
31 expected values and 29 V6 collection trials, without changing their oracles.
