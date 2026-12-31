# Which limit stops realistic programs

Measuring scripts of the study that follows issue 58. They are not part of Pendula and no check runs them.

```
bash limits/run.sh              # sizes and split certificates, about 15 minutes
bash limits/run.sh raised-too   # also the current certificates with every limit raised, slow, up to 14 GiB
```

- `probe.lean`: for each function, the reading steps, the number of paths, and for each goal the number of
  branches the current certificate would need, next to the size of a case split that stops at impossible paths.
- `Tree.lean`: a prototype certificate that splits on one inequality at a time, with its soundness theorem.
  The theorem uses no axiom.
- `tree.lean`: builds such certificates and has Lean's kernel check them.
- `variant.py`: the changes applied to the temporary copies.

`programs/` holds the programs of `claude/compare-checkers` that this study needs.
