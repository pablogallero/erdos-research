#!/usr/bin/env python3
"""Session 206: sum the slice logs of the networkless Job deploy/kawane/job.yaml (Kawane's C++ verifier,
Zenodo 24995153 v3) and compare the totals with the counts the author published (fixed_omega6_summary.json,
read from the zip parts in notes/data/kawane-v3/, after checking the zip's SHA-256).

Usage: python3 -I scripts/kawane_v3_check/sum_slices.py LOG [LOG ...]
  Each LOG is the pod log of one index (copied with mcp__cluster__logs), e.g. notes/data/kawane-v3/run/slice-03.log.
Exit: 0 = the 51 564 tasks are covered exactly once, every slice ended with EXIT=0, weird = UNRES = 0 and every
          summed counter equals the published one (their run is reproduced);
      1 = no problem so far, but slices are missing;
      2 = a problem: a mismatch, weird/UNRES > 0, EXIT != 0, a bad 'Built' line, overlapping or malformed slices.
The logs are treated as data (parsed with regular expressions); nothing in them is executed.
"""
import hashlib
import io
import json
import os
import re
import sys
import zipfile

TOTAL_TASKS = 51564
ZIP_SHA256 = "c63626429c96612e77be38fd6cebf09573e49baf04619fad8acee931de66b88a"
# Session 208: SHA-256 of scripts/verify_part1_opan6_full.cpp inside that zip (computed here from the parts); the image prints
# it (sha256sum at build time) as the first log line, so every slice must show it, and all slices the same binary hash.
CPP_SHA256 = "e20ba5ba938b35d0c28dc50c1b7d0f6d54f012bc36390ad7b56a7812846a50be"
RE_CPP = re.compile(r"^([0-9a-f]{64})  scripts/verify_part1_opan6_full\.cpp$")
RE_BIN = re.compile(r"^([0-9a-f]{64})  \S*kawane-verify$")
ZIP_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "notes", "data", "kawane-v3")
# log counter -> key in fixed_omega6_summary.json
MAP = {
    "d4_total": "d4_tasks_total",
    "d4_full": "depth4_killed_full",
    "d5_total": "depth5_total_nodes",
    "d5_mod": "depth5_killed_mod_cge",
    "d5_cwin": "depth5_concrete_window_cores",
    "sliv_empty": "sliver_empty_killed",
    "sliv_unroll": "sliver_unrolled_closed",
    "pareto": "pareto_minimal_leaves_certified",
    "conc": "concrete_subset_sum_checks",
    "UNRES": "unresolved_symbolic_nodes",
    "weird": "weird_found",
    "eq2_lo_d4_loop": "audit_eq2_lo_d4_loop",
    "cap80_d4_loop": "audit_cap80_d4_loop",
    "max_fin_e_d4_loop": "audit_max_fin_e_d4_loop",
}
BUILT_OK = "Built 51564 depth-4 tasks"
BUILT_INV = "(ub>=2: 1010, eq2_d03=0/0, cap80_d03=0, eq2_d4_alg=0/0"
RE_PROG = re.compile(r"^\[progress\] (\d+)/(\d+) \(slice \[(\d+),(\d+)\)\) t=\S+ (.*)$")
RE_FINAL = re.compile(r"^FINAL time=\S+ (.*)$")
RE_EXIT = re.compile(r"^EXIT=(\d+)\s*$")
RE_KV = re.compile(r"(\w+)=(\d+)")


def published():
    parts = sorted(f for f in os.listdir(ZIP_DIR) if f.startswith("kawane-erdos470-v3.zip.part"))
    data = b"".join(open(os.path.join(ZIP_DIR, f), "rb").read() for f in parts)
    if hashlib.sha256(data).hexdigest() != ZIP_SHA256:
        sys.exit("zip SHA-256 mismatch: the parts in notes/data/kawane-v3/ are not the published zip")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        return json.loads(z.read("fixed_omega6_summary.json"))


def parse(path):
    """-> (lo, hi, counters, problems) for one slice log; counters["_bin"] = the binary's SHA-256."""
    problems, built, prog, final, ex, cpp, binh = [], False, None, None, None, None, None
    for line in open(path, encoding="utf-8", errors="replace"):
        line = line.rstrip("\n")
        if RE_CPP.match(line):
            cpp = RE_CPP.match(line).group(1)
        elif RE_BIN.match(line):
            binh = RE_BIN.match(line).group(1)
        elif line.startswith("Built "):
            built = line.startswith(BUILT_OK) and BUILT_INV in line
            if not built:
                problems.append("bad Built line: " + line[:200])
        elif RE_PROG.match(line):
            m = RE_PROG.match(line)
            if m.group(1) == m.group(2):  # the slice's last progress line has its complete counters
                prog = (int(m.group(3)), int(m.group(4)), dict((k, int(v)) for k, v in RE_KV.findall(m.group(5))))
        elif RE_FINAL.match(line):
            final = dict((k, int(v)) for k, v in RE_KV.findall(RE_FINAL.match(line).group(1)))
        elif RE_EXIT.match(line):
            ex = int(RE_EXIT.match(line).group(1))
    if cpp != CPP_SHA256:
        problems.append("source SHA-256 %s is not the published verify_part1_opan6_full.cpp" % cpp)
    if binh is None:
        problems.append("no binary SHA-256 line")
    if not built and not problems:
        problems.append("no Built line")
    if prog is None:
        problems.append("no final [progress] line")
    if final is None:
        problems.append("no FINAL line")
    if ex != 0:
        problems.append("EXIT=%s" % ex)
    if problems:
        return None, None, {}, problems
    lo, hi, c = prog
    for k, v in final.items():
        if k in c and c[k] != v:
            problems.append("FINAL %s=%d but progress %s=%d" % (k, v, k, c[k]))
        c[k] = v
    if c.get("d4_total") != hi - lo:
        problems.append("d4_total=%s but slice [%d,%d)" % (c.get("d4_total"), lo, hi))
    c["_bin"] = binh
    return lo, hi, c, problems


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    pub = published()
    bad, spans, tot, bins = False, [], dict((k, 0) for k in MAP), set()
    for path in argv[1:]:
        lo, hi, c, problems = parse(path)
        if problems:
            bad = True
            print("PROBLEM %s: %s" % (path, "; ".join(problems)))
            continue
        spans.append((lo, hi, path))
        bins.add(c["_bin"])
        for k in MAP:
            if k not in c:
                bad = True
                print("PROBLEM %s: counter %s missing" % (path, k))
            else:
                tot[k] += c[k]
        print("slice [%d,%d) %s: weird=%d UNRES=%d d5_total=%d" % (lo, hi, path, c.get("weird", -1), c.get("UNRES", -1), c.get("d5_total", -1)))
    if len(bins) > 1:
        bad = True
        print("PROBLEM the slices ran different binaries: %s" % ", ".join(sorted(bins)))
    spans.sort()
    covered, pos = 0, 0
    for lo, hi, path in spans:
        if lo < pos:
            bad = True
            print("PROBLEM overlap at %s [%d,%d)" % (path, lo, hi))
        elif lo > pos:
            print("gap [%d,%d)" % (pos, lo))
        covered += hi - lo
        pos = max(pos, hi)
    if pos < TOTAL_TASKS:
        print("gap [%d,%d)" % (pos, TOTAL_TASKS))
    if pos > TOTAL_TASKS:
        bad = True
        print("PROBLEM slices go beyond %d" % TOTAL_TASKS)
    if tot["weird"] or tot["UNRES"] or tot["cap80_d4_loop"] or tot["eq2_lo_d4_loop"]:
        bad = True
        print("PROBLEM weird=%d UNRES=%d cap80=%d eq2_lo=%d" % (tot["weird"], tot["UNRES"], tot["cap80_d4_loop"], tot["eq2_lo_d4_loop"]))
    complete = covered == TOTAL_TASKS and not bad
    print("covered %d / %d tasks in %d slice(s)" % (covered, TOTAL_TASKS, len(spans)))
    for k, pk in MAP.items():
        flag = ""
        if complete and tot[k] != pub[pk]:
            flag, bad = "  MISMATCH", True
        print("  %-18s %12d   published %-32s %12d%s" % (k, tot[k], pk, pub[pk], flag))
    if bad:
        print("RESULT: PROBLEM (look at it before anything else)")
        return 2
    if not complete:
        print("RESULT: incomplete, no problem so far")
        return 1
    print("RESULT: their run is reproduced: 51 564 tasks, weird = 0, UNRES = 0, every counter as published")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
