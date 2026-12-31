# A complete check with split certificates (issue 60)

Study scripts, not part of Pendula; no check runs them. The results are in issue 60.

```
source limits/split/setup.sh
copy full                              # official checker with split certificates, steps 65536
copy restart --restart                 # one kernel step counter per function
copy quiet4096 --quiet --steps 4096    # for the existing tests
copy always --always-split             # split search for every goal
python3 -I limits/split/measure.py /tmp/split/full nine
python3 -I limits/split/measure.py /tmp/split/full pairs
python3 -I limits/split/measure.py /tmp/split/full files
bash limits/split/tests.sh /tmp/split/quiet4096
```

`apply.py --k2` makes the same change to a copy of `claude/k2-ready` (`git archive` it first).
`forge.py CERT OUT_DIR` writes forged versions of a split certificate. Raw results: `results/`.
