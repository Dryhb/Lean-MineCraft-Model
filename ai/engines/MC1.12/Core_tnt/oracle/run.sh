#!/bin/sh
# Java ORACLE harness for MC1.12/Core_tnt: runs the REAL vanilla 1.12.2 server jar (ai/Other_MC_version/server_1_12.jar,
# git-ignored), remapped to MCP names by Remap.java (mapping: ai/Other_MC_version/mcp_map/mcp.srg = public MCP 1.12.2
# joined.srg + mcp_stable-39 names). Compiles with a JDK 21 javac (--release 8), runs on the Prism Java 8 runtime.
# Usage: ./run.sh <Class> [args]   (memory-capped). ./run.sh --remap rebuilds server_mcp.jar.
set -e
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java
JC=$P/java-runtime-delta/bin; J8=$P/jre-legacy/bin
cd "$(dirname "$0")"; M=../../../../Other_MC_version; JAR=$M/mcp_map/server_mcp.jar; mkdir -p out
X="--add-exports java.base/jdk.internal.org.objectweb.asm=ALL-UNNAMED --add-exports java.base/jdk.internal.org.objectweb.asm.commons=ALL-UNNAMED"
if [ "$1" = "--remap" ] || [ ! -f $JAR ]; then
  $JC/javac $X -d out/remap Remap.java
  systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 $JC/java $X -Xmx4g -cp out/remap Remap $M/server_1_12.jar $M/mcp_map/mcp.srg $JAR
  [ "$1" = "--remap" ] && exit 0
fi
C=$1; shift
$JC/javac -source 8 -target 8 -nowarn -Xlint:-options -sourcepath . -d out -cp $JAR $C.java
systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 $J8/java -Xmx3g -cp "$JAR:out" $C "$@"
