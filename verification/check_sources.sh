#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u checks.log -
echo "Paper files and finite calculations match"
