#!/bin/sh
# Java ORACLE harness: runs the real Minecraft 26.3 classes headless (registries bootstrapped, no world, no server)
# to dump exact block collision VoxelShapes and answer collision queries for the C engine's tests.
# Needs the 26.3 client jar + its libraries (Prism instance) and a Java 25 JDK (javac). Nothing of it goes into the repo
# except these sources. Usage: ./run.sh Boot   (memory-capped)
set -e
P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher
J=$P/java/java-runtime-epsilon/bin
CP=$(python3 - "$P" <<'PY'
import json, os, sys
P = sys.argv[1]; j = json.load(open(P + "/meta/net.minecraft/26.3.json")); out = []
for l in j.get("libraries", []):
    g, a, v = l["name"].split(":")[:3]
    p = os.path.join(P, "libraries", *g.split("."), a, v, f"{a}-{v}.jar")
    if os.path.exists(p): out.append(p)
print(":".join(out + [P + "/libraries/com/mojang/minecraft/26.3/minecraft-26.3-client.jar"]))
PY
)
cd "$(dirname "$0")"; mkdir -p out
systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 sh -c "$J/javac -sourcepath . -d out -cp '$CP' $1.java && $J/java -Xmx3g -cp '$CP:out' $1 ${2:-}"
