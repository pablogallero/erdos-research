"""Split the third-party certificate chain LiteralPart000 … LiteralPart056 into independent modules.

Context: notes/erdos-470.md (session 166), scripts/regnier-omega5-replay.sh.

In AndrewRegnier/erdos-470-six-primes each LiteralPart<k> imports LiteralPart<k-1>, so checking part k needs
the oleans of all earlier parts (≈ 4 CPU-h in total), and oleans do not survive between sessions. The only
identifiers that cross parts are `block<N>` (a one-line `def block<N> : Box := …`) and `block<N>Closed`
(`theorem block<N>Closed : block<N>.Closed := by …`). So part k can be checked on its own if its
`import LiteralPart<k-1>` is replaced by `import LiteralReplay` plus an *interface*: the verbatim `def` lines of
the earlier blocks it uses and their `Closed` statements, with `sorry` as proof. Every interface statement is
proved for real in the part that defines it, and references only point to earlier parts (the original import
chain is linear), so checking every part this way checks the whole chain.

ExactNineFive (the final theorem) gets the same treatment: `import LiteralPart056` becomes `import LiteralReplay`
plus the statement of `nineFiveRootClosed` (copied verbatim from LiteralPart056) with `sorry`.

usage: python3 -I scripts/regnier_split.py PORTDIR OUTDIR
Writes OUTDIR/LiteralPart*.lean and OUTDIR/ExactNineFive.lean, and prints, per file, how many interface
declarations it got. The only `sorry`s in OUTDIR are the interface lines (the script checks this).
"""
import os
import re
import sys

port, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
parts = sorted(f for f in os.listdir(port) if re.fullmatch(r'LiteralPart\d{3}\.lean', f))
src = {f: open(os.path.join(port, f), encoding='utf-8').read() for f in parts}

box_def = {}    # N -> (part index, verbatim def line)
for i, f in enumerate(parts):
    for m in re.finditer(r'^def block(\d+) : Box := .*$', src[f], re.M):
        box_def[int(m.group(1))] = (i, m.group(0))
    if 'sorry' in src[f]:
        sys.exit(f'{f} already contains sorry')

HDR = 'namespace OddWeirdSubproblems\n'


def iface(lines):
    return ''.join(l + '\n' for l in lines) + '\n'


for i, f in enumerate(parts):
    s = src[f]
    own = {int(n) for n in re.findall(r'^def block(\d+) : Box', s, re.M)}
    used = {int(n) for n in re.findall(r'\bblock(\d+)(?:Closed)?\b', s)}
    ext = sorted(used - own)
    lines = []
    for n in ext:
        j, d = box_def[n]
        if j >= i:
            sys.exit(f'{f}: block{n} is defined in a later part')
        lines += [d, f'theorem block{n}Closed : block{n}.Closed := by sorry']
    if i > 0:
        first = s.split('\n', 1)[0]
        assert first == f'import LiteralPart{i - 1:03d}', (f, first)
        s = 'import LiteralReplay\n' + s.split('\n', 1)[1]
    else:
        assert s.startswith('import LiteralReplay\n')
    if lines:
        assert s.count(HDR) == 1, f
        s = s.replace(HDR, HDR + '\n-- interface (split check, scripts/regnier_split.py)\n' + iface(lines), 1)
    assert s.count('sorry') == len(ext)
    open(os.path.join(out, f), 'w', encoding='utf-8').write(s)
    print(f, len(ext))

# final assembly
s = open(os.path.join(port, 'ExactNineFive.lean'), encoding='utf-8').read()
m = re.search(r'^theorem nineFiveRootClosed : (.*) :=', src[parts[-1]], re.M)
assert m and 'import LiteralPart056\n' in s
s = s.replace('import LiteralPart056\n', 'import LiteralReplay\n', 1)
s = s.replace('open OddWeirdSubproblems\n',
              'open OddWeirdSubproblems\n\n-- interface (split check, scripts/regnier_split.py)\n'
              f'theorem OddWeirdSubproblems.nineFiveRootClosed : {m.group(1)} := by sorry\n', 1)
assert s.count('sorry') == 1
open(os.path.join(out, 'ExactNineFive.lean'), 'w', encoding='utf-8').write(s)
print('ExactNineFive.lean 1')
