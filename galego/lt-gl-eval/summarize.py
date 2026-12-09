"""Turn LanguageTool --json output into a TSV of matches (one row per match).

Usage: python3 -I summarize.py out.json corpus.txt matches.tsv
Columns: n, rule_id, category, flagged, context (flagged span in [[ ]]), first suggestions, label.
The label column is filled by hand (TP = real error in the source text, FP = false alarm,
EX = extraction artefact of extract.py, ? = unsure); this script writes it empty.
"""
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
txt = open(sys.argv[2], encoding="utf-8").read()
with open(sys.argv[3], "w", encoding="utf-8") as f:
    f.write("n\trule\tcategory\tflagged\tcontext\tsuggestions\tlabel\n")
    for i, m in enumerate(sorted(d["matches"], key=lambda m: (m["rule"]["id"], m["offset"])), 1):
        o, l = m["offset"], m["length"]
        ctx = (txt[max(0, o - 45):o] + "[[" + txt[o:o + l] + "]]" + txt[o + l:o + l + 35]).replace("\n", " ⏎ ").replace("\t", " ")
        sug = " | ".join(r["value"] for r in m["replacements"][:3]).replace("\t", " ")
        f.write(f"{i}\t{m['rule']['id']}\t{m['rule']['category']['id']}\t{txt[o:o+l]}\t{ctx}\t{sug}\t\n")
print(len(d["matches"]), "matches")
