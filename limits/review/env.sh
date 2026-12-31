export PATH="$(dirname $(ls -d ~/.cache/pendula-lean/*/bin/lake)):$PATH"
cd /tmp/rv
snap(){ ls -d /tmp/rv/snap/$1/*|head -1; }
P=/home/user/pendula/.lake/build/bin/pendula; P64=/tmp/rv/s64/.lake/build/bin/pendula
t(){ d=h/$2_$3_$4; [ -d $d ] || python3 -I hostile.py $2 $3 $4 $d; mkdir -p hs/$2_$3_$4; $P snapshot $d hs/$2_$3_$4 >/dev/null 2>&1; s=$(ls -d hs/$2_$3_$4/*|head -1); c=$(mktemp -u h/XXXXXXXX.pcert)
 r=$( ulimit -v ${V:-13000000}; /usr/bin/time -f "%es %MKiB" timeout ${T:-45} $1 prove $s $c $d --lang en 2>&1 | grep -oE "[A-Z]+_LIMIT|KERNEL_[A-Z]+|NO_DERIVATION|REFUTED|PROVED|out of memory|bad_alloc|overflow|P[0-9]{4}|status [0-9]+|signal [0-9]+|^[0-9.]+s .*" | sort -u | tr '\n' ' '); echo "$r [$2 n=$3 k=$4 $(echo $1|grep -q s64 && echo 65536 || echo today)]"; }
k3 () 
{ 
    ( cd s64;
    ulimit -v 12000000;
    echo "$1 $2 $3 :: $(timeout ${T:-70} lake env lean --run kern3.lean $(snap $1) $2 $3 2>&1 | tail -${L:-2} | tr '\n' ' ') exit $?" )
}
