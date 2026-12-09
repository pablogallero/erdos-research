#!/bin/sh
# Reproducible false-positive measurement of LanguageTool's Galician (gl) rules on a corpus of
# reviewed Galician text (Firefox's Galician localisation, mozilla-l10n/firefox-l10n).
#
# Usage: sh galego/lt-gl-eval/run.sh [WORKDIR] [FIREFOX_L10N_SHA] [NOS_SHA]
#   WORKDIR defaults to /tmp/ltenv (≈ 330 MB: JRE, Maven, 143 jars, corpus). Nothing goes in the repo.
#   Output: WORKDIR/out.json (raw LT matches) and WORKDIR/matches.tsv (one row per match, label empty).
#   Then: python3 -I galego/lt-gl-eval/labels.py WORKDIR/matches.tsv (only valid for the pinned sha).
#   Second corpus (edited prose, CC0): 3000 sentences sampled from proxectonos/nos_gl_CC0 (sample_nos.py)
#   → WORKDIR/nos/out.json, WORKDIR/nos/matches.tsv; labels: labels_nos.py.
# Notes:
#   * Java does not use the sandbox's HTTP proxy, so Maven goes through relay.py (localhost →
#     repo.maven.apache.org via Python urllib, which does).
#   * Spelling is off: hunspell has no native library for linux-aarch64 in LT 6.8, so only
#     grammar/style/typography rules are measured.
#   * Corpus extraction (extract.py) keeps Fluent values with ≥ 5 words and no placeables other
#     than -brand-* terms (replaced by "Firefox"), no markup; one segment per paragraph.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-/tmp/ltenv}
SHA=${2:-56e6f4b4ed27}
NOS=${3:-1f1deb205daf}
LTV=6.8
PORT=18765
mkdir -p "$W/dl" "$W/proj" "$W/corpus/ftl" "$W/nos"

if [ ! -x "$W/jre/bin/java" ]; then
  U=$(curl -s https://api.github.com/repos/adoptium/temurin21-binaries/releases/latest |
      python3 -I -c 'import json,sys,platform; a="aarch64" if platform.machine() in ("aarch64","arm64") else "x64"; print([x["browser_download_url"] for x in json.load(sys.stdin)["assets"] if ("jre_%s_linux_hotspot" % a) in x["name"] and x["name"].endswith(".tar.gz")][0])')
  timeout 600 curl -sL -o "$W/dl/jre.tgz" "$U"
  mkdir -p "$W/jre" && tar xzf "$W/dl/jre.tgz" -C "$W/jre" --strip-components=1
fi
if [ ! -x "$W/mvn/bin/mvn" ]; then
  timeout 600 curl -sL -o "$W/dl/mvn.tgz" https://repo.maven.apache.org/maven2/org/apache/maven/apache-maven/3.9.9/apache-maven-3.9.9-bin.tar.gz
  mkdir -p "$W/mvn" && tar xzf "$W/dl/mvn.tgz" -C "$W/mvn" --strip-components=1
fi
export JAVA_HOME="$W/jre"

if [ ! -d "$W/lib" ]; then
  cat > "$W/settings.xml" <<EOF
<settings><mirrors><mirror><id>relay</id><mirrorOf>*</mirrorOf><url>http://127.0.0.1:$PORT</url></mirror></mirrors></settings>
EOF
  cat > "$W/proj/pom.xml" <<EOF
<project xmlns="http://maven.apache.org/POM/4.0.0"><modelVersion>4.0.0</modelVersion>
<groupId>x</groupId><artifactId>ltgl</artifactId><version>1</version><dependencies>
<dependency><groupId>org.languagetool</groupId><artifactId>language-gl</artifactId><version>$LTV</version></dependency>
<dependency><groupId>org.languagetool</groupId><artifactId>languagetool-commandline</artifactId><version>$LTV</version></dependency>
</dependencies></project>
EOF
  timeout 1500 python3 -I "$HERE/relay.py" $PORT >/dev/null 2>&1 &
  RELAY=$!
  timeout 5 tail -f /dev/null || true
  (cd "$W/proj" && timeout 1200 "$W/mvn/bin/mvn" -q -B -s "$W/settings.xml" -Dmaven.repo.local="$W/m2" \
     org.apache.maven.plugins:maven-dependency-plugin:3.8.1:copy-dependencies -DoutputDirectory="$W/lib")
  kill $RELAY 2>/dev/null || true
fi

if [ ! -s "$W/corpus/corpus.txt" ]; then
  curl -s "https://api.github.com/repos/mozilla-l10n/firefox-l10n/git/trees/$SHA?recursive=1" |
    python3 -I -c 'import json,sys; print("\n".join(x["path"] for x in json.load(sys.stdin)["tree"] if x["path"].startswith("gl/") and x["path"].endswith(".ftl")))' > "$W/corpus/gl-ftl.txt"
  while read -r p; do
    curl -s "https://raw.githubusercontent.com/mozilla-l10n/firefox-l10n/$SHA/$p" -o "$W/corpus/ftl/$(echo "$p" | tr / _)"
  done < "$W/corpus/gl-ftl.txt"
  python3 -I "$HERE/extract.py" "$W/corpus/ftl" "$W/corpus/corpus.txt"
fi

timeout 1200 "$W/jre/bin/java" -Xmx2g -cp "$W/lib/*" org.languagetool.commandline.Main \
  -l gl --json -d HUNSPELL_RULE "$W/corpus/corpus.txt" > "$W/out.json"
python3 -I "$HERE/summarize.py" "$W/out.json" "$W/corpus/corpus.txt" "$W/matches.tsv"

if [ ! -s "$W/nos/corpus.txt" ]; then
  for f in cv_editorial_galaxia cv_consello_da_cultura_galega cv_nos_diario; do
    curl -s "https://raw.githubusercontent.com/proxectonos/nos_gl_CC0/$NOS/TXT/$f.txt" -o "$W/nos/$f.txt"
  done
  python3 -I "$HERE/sample_nos.py" "$W/nos/corpus.txt" 1000 "$W/nos/cv_editorial_galaxia.txt" \
    "$W/nos/cv_consello_da_cultura_galega.txt" "$W/nos/cv_nos_diario.txt"
fi
timeout 1200 "$W/jre/bin/java" -Xmx2g -cp "$W/lib/*" org.languagetool.commandline.Main \
  -l gl --json -d HUNSPELL_RULE "$W/nos/corpus.txt" > "$W/nos/out.json"
python3 -I "$HERE/summarize.py" "$W/nos/out.json" "$W/nos/corpus.txt" "$W/nos/matches.tsv"
