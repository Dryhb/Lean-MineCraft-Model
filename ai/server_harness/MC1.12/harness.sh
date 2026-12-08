#!/bin/sh
# Starts the JSON-lines harness (protocol: README.md). Needs a Java 8 runtime (the 1.12.2 server's target); override with
# JAVA=/path/to/java. Extra args: harness.sh [WSim start.txt trigger.txt ticks]  (text mode of the C-engine comparisons)
cd "$(dirname "$0")"
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java
JAVA=${JAVA:-$( [ -x $P/jre-legacy/bin/java ] && echo $P/jre-legacy/bin/java || command -v java )}
[ -d build/classes ] || sh build.sh >&2
MAIN=${1:-Harness}; [ $# -gt 0 ] && shift
exec $JAVA -Xmx2g -cp build/server_mcp.jar:build/classes $MAIN "$@" 2>>build/harness.log
