A=origin/claude/k2-main-2-language; B=origin/claude/k2-main-3-split
s(){ git show $1:$2 | tr -d '\r'; }
for p in Command:CommandCore Proof/Replay:Proof/ReplayCore Proof/Comparison:Proof/ComparisonCore; do echo "##### $p"; diff -u <(s $A Pendula/${p%%:*}.lean) <(s $B Pendula/${p#*:}.lean); echo "--- remaining ${p%%:*}"; s $B Pendula/${p%%:*}.lean; done
for f in Pendula/Diagnostics.lean Pendula/Render.lean TestDiagnostics.lean; do diff -u <(s $A $f) <(s $B $f); done
