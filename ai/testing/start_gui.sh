#!/usr/bin/env bash
# Start the Ultimate_Model test bench GUI
cd "$(dirname "$(readlink -f "$0")")" && exec .venv/bin/python gui.py "$@"
