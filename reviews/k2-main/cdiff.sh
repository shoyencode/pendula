A=/home/user/w/$1/.lake/build/ir; B=/home/user/w/$2/.lake/build/ir
cd $A; for f in $(find . -name '*.c'); do if [ -f $B/$f ]; then cmp -s $f $B/$f || echo "differs $f"; else echo "gone $f"; fi; done; cd $B; for f in $(find . -name '*.c'); do [ -f $A/$f ] || echo "new $f"; done; echo total $(cd $A; find . -name '*.c'|wc -l)
