#!/usr/bin/env python3
"""Closing-criteria check for the omega = 6 search (Erdos #470), generation v2.  Sessions 198 (2026-12-13) and 251.

Read-only: parses notes/data/omega6-v2-roots.txt (the file `scripts/owf-queue.sh read` copies into the repo) as DATA
(ast.literal_eval on the counter dict, never eval) and reports, without touching owf:

  route A (Lean reduction, paper section 3): every exact root 3^1 ... 3^ESTAR is DONE with nfail 0.
          Together with E* = 51 (scripts/three_e0_exact.py) and ErdosResearch/OddWeirdRegionClose.lean this closes omega = 6
          (the branch 3 does not divide n is OddWeirdCoprimeThree.lean).
  route B (owf's own region test): some root E has a CLOSED line and every root 1 ... E-1 is DONE with nfail 0.
          (Also check in the log that the CLOSED run started at E: this script cannot see the log.)
          This is the EXPECTED route: the run for 3^E tries the region child (3, >= E) before the exact child, so at
          E = ESTAR the outcome is CLOSED and no line "ESTAR DONE" is ever written.
          CLOSED at E < ESTAR is reported as a PROBLEM (session 251): some m coprime to 6 with omega(m) = 5 has
          sigma(m)/m > 4/3 and 3^(ESTAR-1) m deficient, so no closing rule can close the region child (3, >= E).
          Roots above the closing root (a worker that was free takes 3^(E+1)) are not needed and are ignored.

It also flags malformed lines, duplicates and conflicting outcomes, and FOUND / ERROR lines, and prints the markdown table
for the draft's section 4 (`--table`).  Exit codes: 0 = closed by route A or B, 1 = not closed yet, 2 = problem in the
file (malformed, conflict, FOUND, ERROR, nfail > 0).
Usage: python3 -I scripts/omega6_close_check.py [ROOTS_FILE] [--estar=51] [--table]
"""
import ast
import re
import sys

LINE = re.compile(r'^(\d+) (DONE|FOUND|CLOSED|ERROR) (\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ)(?: (.*))?$')


def parse(path):
    roots, problems = {}, []
    with open(path, encoding='utf-8') as f:
        for no, raw in enumerate(f, 1):
            s = raw.rstrip('\n')
            if not s.strip():
                continue
            m = LINE.match(s)
            if not m:
                problems.append(f'line {no}: malformed: {s[:120]!r}')
                continue
            e, outcome, ts, rest = int(m.group(1)), m.group(2), m.group(3), m.group(4) or ''
            counters = None
            if outcome in ('DONE', 'CLOSED'):
                try:
                    # a CLOSED line is the program's "6 True {...} SECONDS" without "6 True": drop the elapsed time (session 251)
                    counters = ast.literal_eval(re.sub(r'\} \d+(\.\d+)?$', '}', rest.strip()))
                    if not isinstance(counters, dict):
                        raise ValueError('not a dict')
                except (ValueError, SyntaxError) as exc:
                    problems.append(f'line {no}: root {e} {outcome}: unreadable counters ({exc})')
                    counters = None
            if outcome in ('FOUND', 'ERROR'):
                problems.append(f'line {no}: root {e} is {outcome}: {rest[:200]}')
            if counters is not None and counters.get('nfail', 0) != 0:
                problems.append(f'line {no}: root {e} {outcome} with nfail = {counters.get("nfail")}')
            if e in roots:
                old = roots[e]
                if old[0] != outcome:
                    problems.append(f'line {no}: root {e} has conflicting outcomes {old[0]} / {outcome}')
                else:
                    problems.append(f'line {no}: root {e} listed twice ({outcome})')
            roots[e] = (outcome, ts, counters)
    return roots, problems


def ok(entry):
    return entry is not None and entry[0] in ('DONE', 'CLOSED') and entry[2] is not None and entry[2].get('nfail', 1) == 0


def table(roots):
    """Markdown rows: maximal runs of consecutive DONE roots, split by resumed (skip > 0) or not; then the closing root and the total."""
    rows, run = [], []

    def flush():
        if run:
            lo, hi = run[0][0], run[-1][0]
            nodes = sum(c['n'] for _, c in run)
            fails = sum(c['nfail'] for _, c in run)
            resumed = run[0][1].get('skip', 0) > 0
            rng = f'3^{lo}' if lo == hi else f'3^{lo} … 3^{hi}'
            nodes_s = f'{nodes:,}'.replace(',', ' ')
            rows.append(f'| {rng} | DONE{" (resumed, `skip` > 0)" if resumed else ""} | {nodes_s} | {fails} |')
            run.clear()

    for e in sorted(roots):
        outcome, _, c = roots[e]
        if outcome != 'DONE' or c is None:
            flush()
            if outcome == 'CLOSED' and c is not None:
                nodes_s = f'{c["n"]:,}'.replace(',', ' ')
                rows.append(f'| 3^{e} and above | CLOSED (region `v₃ ≥ {e}`) | {nodes_s} | {c["nfail"]} |')
            else:
                rows.append(f'| 3^{e} | {outcome} | | |')
            continue
        if run and (e != run[-1][0] + 1 or (c.get('skip', 0) > 0) != (run[-1][1].get('skip', 0) > 0)):
            flush()
        run.append((e, c))
    flush()
    cs = [c for o, _, c in roots.values() if o in ('DONE', 'CLOSED') and c is not None]
    total = f'{sum(c["n"] for c in cs):,}'.replace(',', ' ')
    rows.append(f'| total | {len(cs)} roots | {total} | {sum(c["nfail"] for c in cs)} |')
    return ['| Roots | Outcome | Nodes (sum over the final run of each root) | Failures |', '|---|---|---|---|'] + rows


def main(argv):
    path, estar, want_table = 'notes/data/omega6-v2-roots.txt', 51, False
    for a in argv:
        if a.startswith('--estar='):
            estar = int(a.split('=', 1)[1])
        elif a == '--table':
            want_table = True
        else:
            path = a
    roots, problems = parse(path)
    done = sorted(e for e in roots if roots[e][0] == 'DONE' and ok(roots[e]))
    missing = [e for e in range(1, estar + 1) if not (e in roots and roots[e][0] == 'DONE' and ok(roots[e]))]
    route_a = not missing
    route_b = [e for e in sorted(roots) if roots[e][0] == 'CLOSED' and ok(roots[e])
               and all(k in roots and roots[k][0] == 'DONE' and ok(roots[k]) for k in range(1, e))]
    closed = sorted(e for e in roots if roots[e][0] == 'CLOSED')
    for e in closed:
        if e < estar:
            problems.append(f'root {e} is CLOSED, but the region (3, >= {e}) cannot close below E* = {estar}: suspect a bug, do not announce')
    print(f'file: {path}: {len(roots)} roots listed, {len(done)} DONE with nfail 0')
    print(f'route A (exact roots 3^1 … 3^{estar} DONE): {"YES" if route_a else "no"}; missing: {missing if missing else "none"}')
    print(f'route B (CLOSED at E with 1 … E-1 DONE): {"YES at E = " + str(route_b) if route_b else "no"}')
    if closed and not route_a and not route_b:
        wait = [k for k in range(1, closed[0]) if not (k in roots and roots[k][0] == 'DONE' and ok(roots[k]))]
        if wait:
            print(f'NOT YET: CLOSED at {closed[0]}, but these roots below it are not DONE: {wait}')
    if route_b:
        extra = sorted(e for e in roots if e > route_b[0])
        print(f'roots needed: 1 … {route_b[0]}' + (f'; ignored (above the closing root): {extra}' if extra else ''))
        roots = {e: r for e, r in roots.items() if e <= route_b[0]}
    for p in problems:
        print('PROBLEM:', p)
    if want_table:
        print('\n'.join(table(roots)))
    if problems:
        return 2
    return 0 if (route_a or route_b) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
