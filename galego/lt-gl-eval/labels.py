"""Hand labels for matches-firefox-56e6f4b.tsv (LanguageTool 6.8, gl, spelling off).

TENTATIVE: written by PGAL (an AI assistant, not a native Galician speaker). Rows marked '?'
need a native reviewer; TP/FP below are the cases judged clear (from the context and the
Firefox source). ST = defensible style advice that Galician software localisation knowingly
does not follow (e.g. 'script', 'hardware', 'actualmente'): neither a bug nor a real error.
Usage: python3 -I labels.py matches.tsv  (rewrites the label column in place, prints totals)
"""
import sys, collections
L = {}
def put(lab, *ns):
    for n in ns:
        for i in (n if isinstance(n, range) else [n]): L[i] = lab
put("TP", 1, 2, 26, 45, 48, 49, 50, 53, 55, 98, 101, 142, range(154, 156), 157, range(159, 162), range(192, 201))
put("FP", 5, 6, range(7, 19), range(20, 26), range(27, 31), range(31, 45), 46, 47, 51, 52, 54, range(57, 61),
    62, 63, 64, 67, 69, 75, 97, 99, 104, 114, 115, range(144, 154), 156, 158, range(162, 174), 174)
put("TP", 45)
put("?", 3, 4, 19, 56, 88, 100, 102, range(122, 142), 143, range(175, 192))
for n in range(61, 98):
    L.setdefault(n, "ST")
for n in range(103, 122):
    L.setdefault(n, "ST")
L[31] = "FP"  # 'parénteses' is masculine in Galician (o paréntese)
rows = open(sys.argv[1], encoding="utf-8").read().splitlines()
out = [rows[0]]; tot = collections.Counter(); per = collections.defaultdict(collections.Counter)
for r in rows[1:]:
    c = r.split("\t"); n = int(c[0]); lab = L.get(n, "?"); c[6] = lab
    tot[lab] += 1; per[c[1]][lab] += 1; out.append("\t".join(c))
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(out) + "\n")
print(dict(tot))
for rule, c in sorted(per.items(), key=lambda x: -sum(x[1].values())):
    print(f"{rule:34s} " + " ".join(f"{k}={v}" for k, v in sorted(c.items())))
