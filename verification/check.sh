#!/bin/sh
# Builds the whole project with Lake from a clean build directory and records the evidence.
# Usage, from the repository root, with `lake` and `lean` 4.35.0 on PATH and the Mathlib of
# `lake-manifest.json` available to Lake (for example after `lake exe cache get`):
#   sh verification/check.sh
# Writes verification/build.log (output of `lake build`), verification/axioms.txt (the
# `#print axioms` lines of Verify.lean) and verification/grep.txt (search for forbidden keywords).
# Exits non-zero if a step fails.
status=0
rm -rf .lake/build

{
  lean --version
  echo "+ lake build"
  lake build
  rc=$?
  echo "exit status $rc"
} > verification/build.log 2>&1
[ "$rc" -eq 0 ] || status=1

lake env lean Verify.lean > verification/axioms.txt 2>&1 || status=1
if grep -v 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' verification/axioms.txt; then
  echo "unexpected line in verification/axioms.txt"
  status=1
fi

{
  echo "+ grep -n -w -E 'sorry|admit|native_decide|axiom' *.lean"
  if grep -n -w -E 'sorry|admit|native_decide|axiom' ./*.lean; then
    echo "matches found"
  else
    echo "no match"
  fi
} > verification/grep.txt 2>&1
grep -q '^no match$' verification/grep.txt || status=1

cat verification/build.log verification/grep.txt
echo "axioms.txt: $(wc -l < verification/axioms.txt) lines"
exit $status
