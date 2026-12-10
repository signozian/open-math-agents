#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the path to the pinned formal-conjectures checkout}" && pwd)
cd "$fc"
if [ ! -f .lake/build/lib/lean/FormalConjectures/ErdosProblems/251.olean ]; then
    lake build FormalConjectures.ErdosProblems.251
fi
exports=$(lake env printenv LEAN_PATH)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$exports"
for module in Remote RemoteBlock; do
    lean --root="$src" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$tmp/$module.olean" "$src/$module.lean"
done
