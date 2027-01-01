# piece 32 runs nanoda beside leanchecker: breaks one of them, or both, and runs the guard. usage: second_fault.sh BUILT_TREE CASE
. /home/user/s/env.sh; d=/home/user/w/sec-$2; [ -e $d ] && exit 9; mkdir -p $d; cd $1; cp -a --parents Pendula Main.lean Verify.lean VerifyPendula.lean lakefile.toml lake-manifest.json lean-toolchain TestGuardCode.lean examples-noyau .lake/build $d/; cd $d; f=TestGuardCode.lean
nan() { sed -i 's/toJson \["propext", "Classical.choice", "Quot.sound"\]/toJson ["propext"]/' $f; }
chk() { sed -i 's/"leanchecker").toString, args := modules.map (·.toString)/"leanchecker").toString, args := modules.map (·.toString) |>.push "Pendula.Absent"/' $f; }
case $2 in nanoda) nan;; leanchecker) chk;; both) nan; chk;; export) sed -i 's/(bin \/ "leanexport")/(bin \/ "leanexport-absent")/' $f;; esac
cmp -s $f $1/$f && echo UNCHANGED
lake env lean -DwarningAsError=true $f > ../sec-$2.log 2>&1; echo "$2 exit $? passed-line=$(grep -c 'nothing replaced' ../sec-$2.log) | $(head -2 ../sec-$2.log | cut -c1-170 | tr '\n' ' ')"
