#!/bin/sh
# Compiles every file with `lean`, in dependency order, against a prebuilt Mathlib.
# Usage, from the repository root:
#   MATHLIB_LEAN_PATH=<LEAN_PATH of a built Mathlib at the pinned revision> sh verification/check.sh
# `lean` (version 4.35.0) must be on PATH. Object files go to ./build, which is not tracked.
# Writes verification/build.log and verification/axioms.txt; exits non-zero if a step fails.
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH}"
mkdir -p build
rm -f build/*.olean verification/axioms.txt
export LEAN_PATH="$PWD/build:$MATHLIB_LEAN_PATH"

run() {
  lean --version || return 1
  for f in HarmonicCollapse CollapseLength ZeckendorfGame ZeckendorfWinner; do
    echo "+ lean -o build/$f.olean $f.lean"
    lean -o "build/$f.olean" "$f.lean"
    rc=$?
    echo "  exit status $rc"
    [ "$rc" -eq 0 ] || return 1
  done
  echo "+ lean AxiomCheck.lean > verification/axioms.txt"
  lean AxiomCheck.lean > verification/axioms.txt
  rc=$?
  echo "  exit status $rc"
  [ "$rc" -eq 0 ] || return 1
  cat verification/axioms.txt
  echo "+ grep -n 'sorry|native_decide|^axiom ' *.lean"
  if grep -n 'sorry\|native_decide\|^axiom ' ./*.lean; then
    echo "  matches found"
    return 1
  fi
  echo "  no match"
}

run > verification/build.log 2>&1
status=$?
cat verification/build.log
exit $status
