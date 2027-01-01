# the release part of scripts/check.sh, with one thing broken. usage: release_fault.sh BUILT_TREE CASE
. /home/user/s/env.sh; d=/home/user/w/rel-$2; [ -e $d ] && exit 9; cp -a $1 $d; cd $d
awk '/^# The acceptance tests/{skip=1} /^# Before the guards/{skip=0} /^# The guards, then/{exit} !skip' scripts/check.sh > scripts/head.sh; echo 'echo REACHED THE GUARDS' >> scripts/head.sh
case $2 in
 good) ;;
 pack) echo 'F Missing.lean' >> tools/files.txt ;;
 install) sed -i '/ReplayCore.lean/d' tools/files.txt ;;
 produce) sed -i 's/CERT_REJECTED")\]/CERT_OTHER")]/' TestRelease.lean; git diff --quiet TestRelease.lean && echo UNCHANGED ;;
 killed) sed -i 's/^releasing=\$!/releasing=$!; (sleep 3; pkill -KILL -P $releasing; kill -KILL $releasing) \&/' scripts/head.sh ;;
esac
bash scripts/head.sh > ../rel-$2.log 2>&1; c=$?; echo "$2 exit $c reached=$(grep -c REACHED ../rel-$2.log) | $(grep -v '^$' ../rel-$2.log | tail -2 | cut -c1-160 | tr '\n' ' ')"
