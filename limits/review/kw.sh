. /tmp/rv/env.sh; cd s64
lake env lean --run kern3.lean $(snap $1) $2 $3 > ../kw_$1_$2_$3 2>&1 & 
sleep 0.3; for i in $(seq 1 280); do q=$(pgrep -f "^[^ ]*lean --run kern3.lean $(snap $1) $2 $3$" | tail -1); [ -z "$q" ] && break; r=$(awk '/VmRSS/{print $2}' /proc/$q/status 2>/dev/null); [ "${r:-0}" -gt ${CAP:-11000000} ] && { kill $q; echo "stopped above $((CAP/1000000)) GB resident after $((i/4))s" >> ../kw_$1_$2_$3; break; }; sleep 0.25; done; wait
echo "$1 $2 $3 :: $(tail -2 ../kw_$1_$2_$3 | tr '\n' ' ')"
