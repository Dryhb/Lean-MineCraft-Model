#!/bin/sh
# Java ORACLE harness for MCB1.7.3/Core_rails: runs the REAL Beta 1.7.3 client World/Entity/Block code (there is no server jar for b1.7.3).
# Jar: ai/Other_MC_version/mcp_map_b173/client_mcp.jar = client_b1_7_3.jar remapped to MCP names (see ai/notes/SOURCES.txt).
# Compiles with a JDK 21 javac (-source 8), runs on the Prism Java 8 runtime (jre-legacy), memory-capped.
# Usage: ./run.sh <Class> [args]
set -e
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java
JC=$P/java-runtime-delta/bin; J8=$P/jre-legacy/bin
cd "$(dirname "$0")"; M=../../../../Other_MC_version; JAR=$M/mcp_map_b173/client_mcp.jar; mkdir -p out
C=$1; shift
$JC/javac -source 8 -target 8 -nowarn -Xlint:-options -sourcepath . -d out -cp $JAR $C.java
exec systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 19 $J8/java -Xmx3g -Djava.awt.headless=true -Dlog4j.configurationFile=$PWD/log4j2-quiet.xml -cp "$JAR:out" $C "$@"
