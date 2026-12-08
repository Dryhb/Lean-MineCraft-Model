#!/bin/sh
# engine_memo/ must be engine/ plus the access recording and nothing else: umrun.h differs by its first comment line only,
# umengine.h by the 2 St fields (rd, bitOf) and the 2 access hooks in cget / cmut.
cd "$(dirname "$0")"
bad=$(diff engine/umengine.h engine_memo/umengine.h | grep '^>' | grep -v 'bitOf\|s->rd\|rd;\|UM_ACCESS\|^> #\|^> $' || true)
nold=$(diff engine/umengine.h engine_memo/umengine.h | grep -c '^<' || true)
extra=$(diff engine/umrun.h engine_memo/umrun.h | grep '^>' | grep -vc 'MEMO COPY' || true)
if [ -n "$bad" ] || [ "$nold" != 2 ] || [ "$extra" != 0 ]; then echo "engine_memo differs from engine in more than the access recording:"; diff engine/umengine.h engine_memo/umengine.h; diff engine/umrun.h engine_memo/umrun.h; exit 1; fi
echo "engine_memo = engine + access recording (ok)"
