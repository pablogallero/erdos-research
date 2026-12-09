import re, sys, glob, os
out = []; seen = set()
brand = re.compile(r"\{\s*-brand-[a-z-]+\s*\}")
for path in sorted(glob.glob(os.path.join(sys.argv[1], "*.ftl"))):
    for line in open(path, encoding="utf-8"):
        if line.lstrip().startswith("#"): continue
        m = re.match(r"^\s*(?:[A-Za-z][\w-]*|\.[\w-]+)\s*=\s*(.*)$", line)
        if not m: continue
        v = m.group(1).strip()
        v = brand.sub("Firefox", v)
        if "{" in v or "}" in v or "<" in v or "&" in v or "%" in v: continue
        if len(v.split()) < 5: continue
        if v in seen: continue
        seen.add(v); out.append((os.path.basename(path), v))
with open(sys.argv[2], "w", encoding="utf-8") as f:
    for p, v in out: f.write(v + "\n\n")
with open(sys.argv[2] + ".src", "w", encoding="utf-8") as f:
    for p, v in out: f.write(p + "\t" + v + "\n")
print(len(out), "segments")
