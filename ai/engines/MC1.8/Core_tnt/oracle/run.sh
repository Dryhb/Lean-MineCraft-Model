#!/bin/sh
# Java ORACLE harness for MC1.8/Core_tnt: runs the REAL vanilla 1.8.9 server code. The jar used is
# ai/Other_MC_version/mcp_map_1_8/server_mcp.jar = server_1_8_9.jar remapped to MCP names (mcp.srg in the same dir) by Remap.java.
# Compiles with a JDK 21 javac (-source 8), runs on the Prism Java 8 runtime (jre-legacy), memory-capped.
# Usage: ./run.sh <Class> [args].  ./run.sh --remap rebuilds server_mcp.jar from ../../../../Other_MC_version/server_1_8_9.jar.
set -e
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java
JC=$P/java-runtime-delta/bin; J8=$P/jre-legacy/bin
cd "$(dirname "$0")"; M=../../../../Other_MC_version; JAR=$M/mcp_map_1_8/server_mcp.jar; mkdir -p out
X="--add-exports java.base/jdk.internal.org.objectweb.asm=ALL-UNNAMED --add-exports java.base/jdk.internal.org.objectweb.asm.commons=ALL-UNNAMED"
if [ "$1" = "--remap" ] || [ ! -f $JAR ]; then
  $JC/javac $X -d out/remap Remap.java
  systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 $JC/java $X -Xmx4g -cp out/remap Remap $M/server_1_8_9.jar $M/mcp_map_1_8/mcp.srg $JAR
  [ "$1" = "--remap" ] && exit 0
fi
C=$1; shift
$JC/javac -source 8 -target 8 -nowarn -Xlint:-options -sourcepath . -d out -cp $JAR $C.java
systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 $J8/java -Xmx3g -Dlog4j.configurationFile=$PWD/log4j2-quiet.xml -cp "$JAR:out" $C "$@"
