#!/bin/sh
# Java ORACLE harness for MC1.15/Core_tnt: runs the REAL vanilla 1.15.2 server classes (ai/Other_MC_version/mappings_1_15/server_mojang.jar =
# official server.jar remapped to Mojang names by ai/engines/MC1.15/tools/RemapMojang.java; see ../../PREP.md) on the Prism Java 8 runtime
# (jre-legacy, 1.8.0_202); compiled with the JDK 21 javac `-source 8 -target 8` (not --release 8: sun.misc.Unsafe is used).
# Classpath = out/shadow (own ServerChunkCache replacement, shadow/) : server_mojang.jar : out. quiet-log4j.xml silences the jar's logging.
# Usage: ./run.sh <Class> [args]      (memory-capped; stdout = the program's output, Bootstrap's System.out redirect is undone by the classes)
#   e.g. ./run.sh WSim start.txt trigger.txt 40      ./run.sh DumpShapes > ...      ./run.sh Boot
set -e
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java
JC=$P/java-runtime-delta/bin; J8=$P/jre-legacy/bin
ORIG=$(pwd); cd "$(dirname "$0")"; JAR=$(pwd)/../../../../Other_MC_version/mappings_1_15/server_mojang.jar; mkdir -p out/shadow out/cls
if [ -z "$(find out/shadow -name '*.class' -newer shadow/net/minecraft/server/level/ServerChunkCache.java 2>/dev/null | head -1)" ]; then
  L=$($JC/javac -source 8 -target 8 -nowarn -Xlint:-options -d out/shadow -cp "$JAR" shadow/net/minecraft/server/level/ServerChunkCache.java 2>&1) || { echo "$L" >&2; exit 1; }
fi
C=$1; shift
if [ ! -f out/cls/$C.class ] || [ -n "$(find . -maxdepth 1 -name '*.java' -newer out/cls/$C.class | head -1)" ]; then
  L=$($JC/javac -source 8 -target 8 -nowarn -Xlint:-options -sourcepath . -d out/cls -cp "$(pwd)/out/shadow:$JAR" $C.java 2>&1) || { echo "$L" >&2; exit 1; }
fi
exec systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 $J8/java -Xmx3g -Dlog4j.configurationFile=$(pwd)/quiet-log4j.xml -Dlog4j2.disable.jmx=true -Dorg.apache.logging.log4j.simplelog.StatusLogger.level=OFF -Dlog4j2.StatusLogger.level=OFF -Duser.dir=$ORIG -cp "$(pwd)/out/shadow:$JAR:$(pwd)/out/cls" $C "$@"
