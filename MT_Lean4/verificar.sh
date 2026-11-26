#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake update
lake exe cache get
lake build
lake env lean Audit.lean
