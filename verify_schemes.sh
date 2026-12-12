#!/bin/sh
# Offline replay. Temporary data and binaries stay inside this directory.
set -eu
cd -P "$(dirname "$0")"
export LC_ALL=C
tmp=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp"
export CLANG_MODULE_CACHE_PATH="$tmp/modules"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic src/check_senders.cpp -o "$tmp/check"
python3 -B src/links.py
gzip -dc evidence/schemes9.txt.gz > "$tmp/table"
"$tmp/check" < "$tmp/table"
python3 -B src/check_patch.py

# Replace the last witness on one line with another valid witness from that
# graph. The size, syntax and graph stay intact. Only the scratch copy changes.
python3 -B - "$tmp/table" <<'PY'
import sys
with open(sys.argv[1], 'r+b') as f:
    for _ in range(2135):
        f.readline()
    row = f.readline()
    if row.split()[9:11] != [b'38', b'465660000'] or not row.endswith(b' 467635000\n'):
        raise SystemExit("mutant target not found")
    f.seek(-10, 1)
    f.write(b'465660000')
PY
status=0
"$tmp/check" < "$tmp/table" > "$tmp/out" 2> "$tmp/err" || status=$?
if [ "$status" -ne 1 ] || [ "$(cat "$tmp/err")" != 'REJECT line 2136 unresolved non-cross comparison' ]; then
    echo "Mutant test failed (exit $status)" >&2
    cat "$tmp/out" "$tmp/err" >&2
    exit 1
fi
printf 'Mutant (467635000 -> 465660000): %s\n' "$(cat "$tmp/err")"
echo 'PASS: complete replay and negative control'
