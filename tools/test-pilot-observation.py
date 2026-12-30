"""V6 transport regression cases, separate from the 31 pilot expectations."""

import errno
import json
from pathlib import Path
import runpy
import signal
import subprocess
import sys
from types import SimpleNamespace
from unittest.mock import patch


pilot = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("test-pilot-maximum.py"))))

FIXTURE = r"""#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int invalid_utf8 = strcmp(argv[1], "invalid-utf8") == 0;
    fputs(argv[2], stdout);
    fputs(argv[3], stderr);
    if (invalid_utf8) fputs("\377\n", stdout);
    if (fflush(stdout) == EOF || fflush(stderr) == EOF) return 2;
    if (strcmp(argv[1], "signal") == 0) raise(SIGTERM);
    if (strcmp(argv[1], "timeout") == 0) for (;;) pause();
    return invalid_utf8 ? 0 : argv[1][0] - '0';
}
"""

VALUE = '{"value":3}\n'
BUSINESS_ERROR = '{"kind":"error","reason":"Limit"}\n'
DIAGNOSTIC = ('{"tag":"PRECONDITION","owner":"Precise::successor","clause":"positive",'
              '"file":"probe.pdl","line":17,"column":8}\n')


def check(out, name, image, inputs, outcome, status, stdout, stderr, entry=pilot.ROOT,
          launched=True, timeout=pilot.TIMEOUT, observation=None):
    try:
        actual = pilot.observe_elf(out, name, image, inputs, entry, timeout=timeout)
    except pilot.ObservationError as exc:
        pilot.require(observation is None and exc.outcome == outcome,
                      f"{name}: attendu {outcome}, observé {exc.outcome}: {exc}")
    else:
        pilot.require(observation is not None and actual == (status, observation),
                      f"{name}: résultat inattendu : {actual!r}")

    log = json.loads((out / "commands.jsonl").read_text(encoding="utf-8").splitlines()[-1])
    expected_log = dict(name=name, entry=entry, outcome=outcome, status=status, launched=launched,
                        origin="private-campaign", timeout_seconds=timeout, expected_sha256=image.sha256)
    pilot.require(all(log.get(key) == value for key, value in expected_log.items()),
                  f"{name}: journal incohérent : {log!r}")
    pilot.require(("observation" not in log if observation is None else log.get("observation") == observation),
                  f"{name}: présence inattendue d'une observation")
    pilot.require((out / log["stdout"]).read_bytes() == stdout
                  and (out / log["stderr"]).read_bytes() == stderr, f"{name}: collecte brute différente")
    if outcome not in ("image-mismatch", "image-unreadable"):
        pilot.require(log["observed_sha256"] == image.sha256, f"{name}: identité non établie")
    print(f"{name}: {outcome} (status={status}, launched={launched})")
    return log


def main(out):
    pilot.require_host()
    out.mkdir(mode=0o700)
    source, elf = out / "fixture.c", out / "fixture.elf"
    source.write_text(FIXTURE, encoding="utf-8")
    pilot.success(pilot.command(out, "fixture-cc", [*pilot.GCC, source, "-o", elf]), "fixture")
    image = pilot.pin_image(out, elf)

    for name, entry, text, outcome, status in (
        ("scalar", pilot.ROOT, VALUE, "result", 0),
        ("result-ok", pilot.SUCCESSOR, '{"kind":"ok","value":-2147483648}\n', "result", 0),
        ("limit", pilot.SUCCESSOR, BUSINESS_ERROR, "business-error", 0),
        ("callee-precondition", pilot.KEEP, DIAGNOSTIC, "k2-diagnostic", 1),
    ):
        check(out, name, image, [str(status), text, ""], outcome, status, text.encode(), b"",
              entry=entry, observation=json.loads(text))

    for name, entry, code, text, outcome in (
        ("missing", pilot.ROOT, 0, "", "missing-output"),
        ("truncated", pilot.ROOT, 0, '{"value":', "truncated-output"),
        ("missing-lf", pilot.ROOT, 0, VALUE[:-1], "truncated-output"),
        ("two-lines", pilot.ROOT, 0, VALUE + VALUE, "extra-output"),
        ("two-objects", pilot.ROOT, 0, VALUE[:-1] + VALUE, "extra-output"),
        ("broken-json", pilot.ROOT, 0, '{"value":\n', "malformed-output"),
        ("duplicate-field", pilot.ROOT, 0, '{"value":2,"value":3}\n', "malformed-output"),
        ("bool-is-not-i32", pilot.ROOT, 0, '{"value":true}\n', "invalid-record"),
        ("float-is-not-i32", pilot.ROOT, 0, '{"value":3.0}\n', "invalid-record"),
        ("out-of-range", pilot.ROOT, 0, '{"value":2147483648}\n', "invalid-record"),
        ("unknown-tag", pilot.ROOT, 1, '{"tag":"PILOT_UNSUPPORTED"}\n', "invalid-record"),
        ("wrong-owner", pilot.SUCCESSOR, 1, DIAGNOSTIC.replace(pilot.SUCCESSOR, pilot.KEEP),
         "invalid-record"),
        ("diagnostic-with-value", pilot.ROOT, 1, '{"tag":"ARGUMENT","value":3}\n', "invalid-record"),
        ("business-error-with-payload", pilot.SUCCESSOR, 0,
         '{"kind":"error","reason":"Limit","value":0}\n', "invalid-record"),
        ("business-error-on-scalar", pilot.KEEP, 0, BUSINESS_ERROR, "invalid-record"),
        ("business-error-status-1", pilot.SUCCESSOR, 1, BUSINESS_ERROR, "incompatible-status"),
        ("diagnostic-status-0", pilot.KEEP, 0, DIAGNOSTIC, "incompatible-status"),
        ("outside-status", pilot.ROOT, 2, VALUE, "incompatible-status"),
    ):
        check(out, name, image, [str(code), text, ""], outcome, code, text.encode(), b"", entry=entry)

    check(out, "invalid-utf8", image, ["invalid-utf8", "", ""], "malformed-output",
          0, b"\xff\n", b"")
    check(out, "stderr", image, ["0", VALUE, "notice"], "unexpected-stderr", 0, VALUE.encode(), b"notice")
    signaled = check(out, "signal", image, ["signal", VALUE, "before signal"], "signal",
                     -signal.SIGTERM, VALUE.encode(), b"before signal")
    pilot.require(signaled["signal"] == signal.SIGTERM, "signal : numéro perdu")
    timed_out = check(out, "timeout", image, ["timeout", '{"value":', "before timeout"], "timeout",
                      None, b'{"value":', b"before timeout", timeout=1)
    pilot.require(timed_out["status_after_timeout"] == -signal.SIGKILL, "délai : processus non récolté")

    replaced = out / "replaced.elf"
    replaced.write_bytes(elf.read_bytes())
    pinned = pilot.pin_image(out, replaced)
    replaced.write_bytes(b"remplacement inerte\n")
    with patch.object(subprocess, "Popen") as launch:
        mismatch = check(out, "replaced", pinned, [], "image-mismatch", None, b"", b"", launched=False)
        launch.assert_not_called()
        pilot.require(mismatch["observed_sha256"] == pilot.image_digest(replaced)
                      != pinned.sha256, "empreinte du remplacement perdue")

    with patch.object(subprocess, "Popen") as launch:
        missing = pilot.Image(out.absolute() / "absent.elf", image.sha256)
        unreadable = check(out, "absent-image", missing, [], "image-unreadable", None, b"", b"",
                           launched=False)
        launch.assert_not_called()
        pilot.require(unreadable["observed_sha256"] is None, "empreinte inventée pour l'image absente")

    failure = OSError(errno.EACCES, "refus simulé")
    with patch.object(subprocess, "Popen", side_effect=failure):
        os_error = check(out, "os-error", image, [], "launch-failed", None, b"", b"", launched=False)
        pilot.require(os_error["errno"] == errno.EACCES, "errno de lancement perdu")

    stat = Path.stat

    def fail_capture_stat(path, *args, **kwargs):
        if path == out / "capture-stat-failed.stderr":
            raise OSError(errno.EIO, "lecture des attributs de capture en échec simulé")
        return stat(path, *args, **kwargs)

    with patch.object(Path, "stat", fail_capture_stat):
        incomplete = check(out, "capture-stat-failed", image, ["0", VALUE, ""], "collection-failed",
                           0, VALUE.encode(), b"")
        pilot.require(incomplete["errno"] == errno.EIO, "errno de collecte perdu")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"Usage: {sys.argv[0]} NEW_EVIDENCE_DIRECTORY")
    main(Path(sys.argv[1]))
