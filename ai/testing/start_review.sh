#!/usr/bin/env bash
# Start the Ultimate_Model proof review deck (refreshes the cards first if Lean files changed)
cd "$(dirname "$(readlink -f "$0")")/.." && exec ./review_proofs "$@"
