#!/usr/bin/env python3
"""Session 251: wall-clock time of the omega = 6 search, from the workers' logs (read-only).  For section 4 of paper/omega6-verification.md.

Every attempt in logs/root-E.log starts with "=== attempt UTC-date START3=E STOP3=E"; its progress lines carry the elapsed seconds
(4th field).  The last attempt of a finished root is measured up to the date of its line in the roots file.  An attempt that was
killed is measured up to its last progress line, which is a slight underestimate.  One process per worker at nice 19: this is
wall-clock time, an UPPER bound for the CPU time of the finished attempts.

Usage: python3 -I scripts/owf_wall_time.py [STATE_DIR (default /lean/state/owf/v2)] [LAST_ROOT (default 51)]
"""
import datetime as dt
import os
import re
import sys

state = sys.argv[1] if len(sys.argv) > 1 else '/lean/state/owf/v2'
last = int(sys.argv[2]) if len(sys.argv) > 2 else 51
utc = lambda s: dt.datetime.strptime(s, '%Y-%m-%dT%H:%M:%SZ')
ends = {int(l.split()[0]): utc(l.split()[2]) for l in open(os.path.join(state, 'omega6-roots.txt')) if l.strip()}
total, tries, first, rows = 0.0, 0, None, []
for e in range(1, last + 1):
    path = os.path.join(state, 'logs', f'root-{e}.log')
    if not os.path.exists(path):
        rows.append((e, None, 0))
        continue
    att = []  # [start, last elapsed seconds]
    for l in open(path, errors='replace'):
        if m := re.match(r'=== attempt (\S+) ', l):
            att.append([utc(m[1]), 0])
        elif (m := re.match(r'progress \d+ \d+ (\d+) ', l)) and att:
            att[-1][1] = int(m[1])
    if e in ends:
        att[-1][1] = (ends[e] - att[-1][0]).total_seconds()
    h = sum(a[1] for a in att) / 3600
    total, tries, first = total + h, tries + len(att), min([a[0] for a in att] + ([first] if first else []))
    rows.append((e, h, len(att)))
    print(f'3^{e}: {h:7.1f} h in {len(att)} attempt(s){"" if e in ends else "  (not finished)"}')
missing = [e for e, h, _ in rows if h is None]
print(f'total {total:.0f} h over {len(rows) - len(missing)} roots, {tries} attempts; first start {first} UTC; '
      f'last end {max((t for e, t in ends.items() if e <= last), default=None)} UTC; no log yet: {missing}')
