#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the path to the pinned formal-conjectures checkout}" && pwd)
cd "$fc"
if [ -e .git ]; then
    actual=$(git rev-parse HEAD)
    if [ "$actual" != "9097e2f90e66d2f6244209cb1c07f7120d17ec53" ]; then
        printf '%s\n' "Unexpected revision of formal-conjectures: $actual" >&2
        exit 1
    fi
fi
if [ ! -f .lake/build/lib/lean/FormalConjectures/ErdosProblems/251.olean ]; then
    lake build FormalConjectures.ErdosProblems.251
fi
deps=$(lake env printenv LEAN_PATH)
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
export LEAN_PATH="$objects:$deps"
lean --version
prior=$(CDPATH= cd -- "$src/../../window-sieve/lean" && pwd)
for name in Remote GrowingBit
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$objects/$name.olean" "$prior/$name.lean" >"$objects/prerequisite.log" 2>&1 || {
         cat "$objects/prerequisite.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/prerequisite.log"; then exit 1; fi
done
for name in Amplify TwoScales Palette Target
do
    printf '\nChecking %s\n' "$name"
    lean --root="$src" -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -o "$objects/$name.olean" "$src/$name.lean" >"$objects/$name.log" 2>&1 || {
         cat "$objects/$name.log"
         exit 1
    }
    cat "$objects/$name.log"
    if grep -F 'sorryAx' "$objects/$name.log"; then exit 1; fi
done
grep -Fq "'Scales251.many_tall' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Amplify.log"
grep -Fq "'Scales251.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/TwoScales.log"
grep -Fq "'Scales251.top_after_entry' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Palette.log"
grep -Fq "'Scales251.target_or_large' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Target.log"
printf '\nVerified all four modules. The distribution and weak-limit arguments are paper proofs.\n'
