#!/bin/bash
# Sync /workspace/lean -> a scratch copy (keeping its .lake/), then build there.
#
#   scripts/build.sh                      build the whole library
#   scripts/build.sh GenSort.Foo.Bar      build one module (and what it imports)
#
# GS_NAME=<name> selects a private scratch copy /scratch/gensort-<name> (default: main), so that
# several builds can run side by side.  All copies share the Mathlib packages of the main copy.
set -u
SRC=/workspace/lean
MAIN=/scratch/gensort-lean
NAME="${GS_NAME:-main}"
if [ "$NAME" = "main" ]; then DST="$MAIN"; else DST="/scratch/gensort-$NAME"; fi
mkdir -p "$DST" /scratch/gensort-logs
rsync -a --delete --exclude '.lake/' --exclude 'lake-manifest.json' "$SRC"/ "$DST"/
cd "$DST" || exit 1
if [ "$NAME" = "main" ]; then
  if [ ! -d .lake/packages/mathlib ]; then
    lake update 2>&1 | tail -5
    lake exe cache get 2>&1 | tail -3
  fi
else
  mkdir -p .lake
  [ -e .lake/packages ] || ln -s "$MAIN/.lake/packages" .lake/packages
  cp "$MAIN/lake-manifest.json" lake-manifest.json
fi
lake build "$@" 2>&1 | grep -v "designed for use with the module system" | tee "/scratch/gensort-logs/build-$NAME.log" \
  | grep -v "^✔\|^⚠.*Ran \|^trace: "
exit "${PIPESTATUS[0]}"
