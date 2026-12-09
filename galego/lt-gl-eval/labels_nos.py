"""Hand labels for matches-nos-1f1deb2.tsv (LanguageTool 6.8, gl, spelling off; proxectonos/nos_gl_CC0 sample).

TENTATIVE, same conventions as labels.py (PGAL, not a native speaker; '?' needs a native reviewer).
The corpus was grammar-corrected by Proxecto Nós for Common Voice, so most real errors should be gone.
Usage: python3 -I labels_nos.py matches.tsv
"""
import sys, collections
L = {}
def put(lab, *ns):
    for n in ns:
        for i in (n if isinstance(n, range) else [n]): L[i] = lab
put("FP", 1, 2, 3, 4, range(13, 32), range(34, 49), range(50, 54), range(55, 59), range(60, 65), range(66, 93),
    range(94, 96), 96, 101, 103, 104, range(105, 115), 116, 117, 118, 120, 121, 123, 129, 131, 133, 135, 136, 138, 141)
put("TP", 6, 49, 54, 59, 93, 137)
put("?", 5, 11, 12, 32, 33, 52, 65, 98, 102, 139, 140)
put("ST", range(7, 11), 97, 99, 100, 115, 119, 122, 124, 125, 126, 127, 128, 130, 132, 134)
L[116] = L[117] = L[118] = L[120] = L[121] = L[123] = L[129] = L[131] = L[133] = L[135] = L[136] = "FP"  # suggestion is a placeholder (EVITAR/ARTICULAR) or the phrase is needed
rows = open(sys.argv[1], encoding="utf-8").read().splitlines()
out = [rows[0]]; tot = collections.Counter(); per = collections.defaultdict(collections.Counter)
for r in rows[1:]:
    c = r.split("\t"); n = int(c[0]); lab = L.get(n, "?"); c[6] = lab
    tot[lab] += 1; per[c[1]][lab] += 1; out.append("\t".join(c))
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(out) + "\n")
print(dict(tot))
for rule, c in sorted(per.items(), key=lambda x: -sum(x[1].values())):
    print(f"{rule:40s} " + " ".join(f"{k}={v}" for k, v in sorted(c.items())))
