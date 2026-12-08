#!/bin/sh
# Builds the harness: remaps server_1_12.jar (obfuscated vanilla 1.12.2 server) to MCP names with src/Remap.java and
# mappings/mcp.srg -> build/server_mcp.jar, then compiles src/*.java -> build/classes.
# Needs a JDK >= 9 javac (for the remapper: the JDK's internal ASM). Override with JAVAC=/path/to/javac.
set -e
cd "$(dirname "$0")"
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java
JAVAC=${JAVAC:-$( [ -x $P/java-runtime-delta/bin/javac ] && echo $P/java-runtime-delta/bin/javac || command -v javac )}
JBIN=$(dirname "$JAVAC")
X="--add-exports java.base/jdk.internal.org.objectweb.asm=ALL-UNNAMED --add-exports java.base/jdk.internal.org.objectweb.asm.commons=ALL-UNNAMED"
mkdir -p build/remap build/classes
if [ ! -f build/server_mcp.jar ] || [ server_1_12.jar -nt build/server_mcp.jar ]; then
  $JAVAC $X -d build/remap src/Remap.java
  $JBIN/java $X -Xmx3g -cp build/remap Remap server_1_12.jar mappings/mcp.srg build/server_mcp.jar
fi
$JAVAC -source 8 -target 8 -nowarn -Xlint:-options -XDignore.symbol.file -d build/classes -cp build/server_mcp.jar \
  src/WSim.java src/Harness.java src/DumpProps.java src/DumpBoxes.java 2>&1 | grep -v "warning\|Unsafe\|^\s*\^\|^import\|static\|^Note\|^[0-9] warnings" || true
echo "built: build/server_mcp.jar build/classes"
