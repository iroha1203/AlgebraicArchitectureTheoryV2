#!/bin/bash
# bash replay.sh /path/to/geth-git /path/to/archsig /new/output-directory
set -eu
if [ "$#" != 3 ]; then echo 'expected Geth git repository, ArchSig binary, new output directory' >&2; exit 2; fi
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
cli=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
test -x "$cli"
mkdir "$3"
work=$(cd "$3" && pwd)
mkdir "$work/pristine" "$work/experiment"
ref=2a2b0419fb966c54fb86b17bbccea743a45b4d2a
git -C "$repo" archive -o "$work/source.tar" "$ref"
tar -xf "$work/source.tar" -C "$work/pristine"
cp "$src"/*.py "$src/position_test.go" "$src/archsig.workspace" "$src/probe.law" "$src/probe.atoms" "$work/experiment/"
if [ ! -f "$work/experiment/variants.py" ]; then cp "$src/../variants.py" "$work/experiment/"; fi
cd "$work/experiment"
export GOWORK=off GOMAXPROCS=3
python3 -B prepare.py ../pristine ..
for f in switches control; do
  (cd "../$f"; go test -c -o "../$f.test" ./core)
  if [ "$(uname -s)" = Darwin ]; then codesign -f -s - "../$f.test"; fi
done
python3 -B probe.py ../switches.test
python3 -B predict.py "$cli"
python3 -B evaluate.py ../control.test ../switches.test
python3 -B fibers.py "$cli"
cp -R ../switches ../grouped
python3 -B batch.py prepare ../grouped
(cd ../grouped; go test -c -o ../grouped.test ./core)
if [ "$(uname -s)" = Darwin ]; then codesign -f -s - ../grouped.test; fi
python3 -B batch.py ../grouped.test
python3 -B static.py ../pristine ..
