#!/usr/bin/env bash
# Start the slides editor (project video deck): ./start_slides.sh [deck.json] [--present [N]]
# no cd: deck paths given relative to the caller's directory must keep working
HERE="$(dirname "$(readlink -f "$0")")"
exec "$HERE/.venv/bin/python" "$HERE/slides/slides.py" "$@"
