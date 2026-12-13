#!/bin/bash
set -euo pipefail
"$EMKG_LEAN" --version
"$EMKG_LEAN" -j2 --trust=0 -DwarningAsError=true "$1"

