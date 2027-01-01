# 5A — experimental local navigation

This folder contains a standard Python 3 LSP server on stdio and a VS Code
adapter without a downloaded dependency. It reads a `verify` report and a
`.pds` capture **chosen explicitly**; it runs neither Lean, nor `verify`, nor a proof,
does not change the sources and makes no network request.

## Usage

On a Linux x86-64 extension host, open exactly one local folder
containing the report, the capture and the flat folder of sources. With a Linux
VS Code host already available, open this folder in a development
instance of the extension located here:

```sh
code --extensionDevelopmentPath=/chemin/vers/Pendula/tools/editor /chemin/vers/espace
```

This command assumes a real Linux extension host; the Windows shim
of `code` does not demonstrate its availability. No installation or
publication is necessary or provided for by this folder.

Execute **Pendula: charger un rapport verify local**, then choose the JSON,
the `.pds` and the source folder. All three selections must be under
the opened root. The located diagnostics appear in **Problèmes**;
hover over the name of a clause to consult the obligations of its function,
and, when a diagnostic explicitly links this clause to an obligation,
its state and witness. The obligations listed for a function are not
automatically attributed to each of its clauses. An absent site does not receive
an invented position. A `--verbose` report adds the statements.

The JSON profiles supported are **1.0, 1.1 and 1.3**, with the proof
and capture profiles of this revision and Lean 4.37.1; **1.2 is refused**.
The report must state `verify`, `library`, a subject identity, a code
consistent with its status and a capture whose name and bytes correspond
to `snapshot`. The form of the fields used is checked, without claiming to
implement JSON Schema in full. The summary must also agree with
the statuses of the functions and diagnostics; a `PROVED` function must
state the four obligations of the strict profile as established.

The capture binds locally the bytes of each input: closed inventory,
imports included, files and open buffers compared without conversion of line
endings. A change, a disappearance or an impossible read withdraws the
diagnostics and imposes a new selection after regeneration of the capture
and of the report. The editor's notifications and a periodic check
every 500 ms trigger this withdrawal; this mechanism is not an
atomic transaction against a concurrent modification. Symbolic links and files
with several links are refused; accesses bounded to the opened root. Maximum
size of each file: 8 MiB; at most 256 sources and 256 tracked buffers.
On an explicit replacement, the old diagnostics are withdrawn without a
staleness warning if the new selection is fresh.

**Limit of trust:** the status and the code displayed are those of the JSON,
not the status of a process observed by the extension. The presence of a subject
does not demonstrate that it was recomputed from the capture; a fabricated
but structurally plausible report cannot be authenticated here. The local
agreement constitutes neither a proof, nor an approval, nor an
attestation. `REFUTED` and `INDETERMINATE` stay as they are. The host displayed
is the one declared in the report.

## Linux trials

The tests take as input the existing local J5 data, without changing
it. The second variable designates the 1.1/1.3 reports produced in
a clean Linux copy; their parent folder contains the associated sources.

```sh
PENDULA_5A_FIXTURES=/chemin/vers/pendula-j5-reference \
PENDULA_5A_ADDITIONAL=/chemin/vers/evidence-records-tables \
python3 tools/editor/test_editor.py
```

Without this data, the corresponding tests are reported as skipped.
The Unicode cases outside the BMP and CRLF include a synthetic fixture distinct
from the reports produced by the project.
