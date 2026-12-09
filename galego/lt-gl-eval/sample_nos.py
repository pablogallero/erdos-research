"""Deterministic sample of proxectonos/nos_gl_CC0 sentences (CC0) for the LanguageTool-gl measurement.

Usage: python3 -I sample_nos.py OUT.txt N FILE1.txt [FILE2.txt ...]
From each file: lines with >= 5 words, de-duplicated, then every k-th line (k = len // N) up to N lines.
One sentence per paragraph (blank line between), so LanguageTool never joins two corpus lines.
"""
import sys
out, n = sys.argv[1], int(sys.argv[2])
segs = []
for path in sys.argv[3:]:
    seen, lines = set(), []
    for l in open(path, encoding="utf-8"):
        l = l.strip()
        if len(l.split()) >= 5 and l not in seen:
            seen.add(l); lines.append(l)
    k = max(1, len(lines) // n)
    segs += lines[::k][:n]
open(out, "w", encoding="utf-8").write("\n\n".join(segs) + "\n")
print(len(segs), "segments,", sum(len(s.split()) for s in segs), "words")
