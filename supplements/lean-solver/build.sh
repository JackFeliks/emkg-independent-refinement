#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.31.0'
if [ "$#" = 0 ]; then
  sh compile.sh EMKG/PanicPolicy EMKG/Field EMKG/Enclose EMKG/Band EMKG/Guard EMKG/Boxes EMKG/Newton EMKG/Solver EMKG/Files EMKG/Standalone EMKG/Validate
fi
sh compile.sh Main
leanc -O3 -ffp-contract=off build/EMKG/PanicPolicy.o build/EMKG/Field.o build/EMKG/Enclose.o build/EMKG/Band.o build/EMKG/Guard.o build/EMKG/Boxes.o build/EMKG/Newton.o build/EMKG/Solver.o build/EMKG/Files.o build/EMKG/Standalone.o build/EMKG/Validate.o build/Main.o -o build/emkg-run.new && mv build/emkg-run.new build/emkg-run
