#!/usr/bin/env python3
"""Independent check of the *data* in Kawane's Zenodo v3 archive (10.5281/zenodo.24995153).

It does NOT run any third-party code: it only parses the JSON/JSONL files (as data) and
re-verifies every explicit witness with our own arithmetic:
  * n == prod p^e, sigma(n) and delta = sigma(n) - 2n are as stated;
  * n is odd, omega(n) is as stated, n is abundant and primitive (n/p deficient for all p | n);
  * the witness divisors are distinct proper divisors of n summing to delta.
It also compares the 229 (3 does not divide n, omega = 7) OPANs with our own list
(notes/data/coprime3-omega7-witnesses.txt, session 176/179).

Usage: python3 -I check_data.py EXTRACTED_ZIP_DIR REPO_ROOT
"""
import json
import sys
from pathlib import Path


def is_probable_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:  # deterministic below 3.3e24; probabilistic above (not needed here)
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sigma_pp(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def check_entry(fac, n_s, sig_s, delta_s, wit, omega=None):
    fac = [(int(p), int(e)) for p, e in fac]
    errs = []
    ps = [p for p, _ in fac]
    if len(set(ps)) != len(ps) or any(not is_probable_prime(p) or p == 2 for p in ps) or any(e < 1 for _, e in fac):
        errs.append("bad factorisation")
    n = 1
    sig = 1
    for p, e in fac:
        n *= p ** e
        sig *= sigma_pp(p, e)
    if str(n) != str(n_s):
        errs.append("n mismatch")
    if sig_s is not None and str(sig) != str(sig_s):
        errs.append("sigma mismatch")
    delta = sig - 2 * n
    if delta_s is not None and str(delta) != str(delta_s):
        errs.append("delta mismatch")
    if omega is not None and len(fac) != omega:
        errs.append("omega mismatch")
    if delta <= 0:
        errs.append("not abundant")
    for i, (p, e) in enumerate(fac):  # primitive: n/p deficient for every p | n
        s2 = sig // sigma_pp(p, e) * sigma_pp(p, e - 1)
        if s2 >= 2 * (n // p):
            errs.append("not primitive")
            break
    if wit is not None:
        w = [int(x) for x in wit]
        if len(set(w)) != len(w):
            errs.append("repeated divisor")
        if any(x <= 0 or x >= n or n % x for x in w):
            errs.append("non proper divisor")
        if sum(w) != delta:
            errs.append("witness sum != delta")
    return errs


def main():
    z = Path(sys.argv[1])
    repo = Path(sys.argv[2])
    total_bad = 0

    def report(name, entries, omega=None):
        nonlocal total_bad
        bad = 0
        for e in entries:
            errs = check_entry(e["factors"], e["n"], e.get("sigma"), e.get("delta"), e.get("witness_divisors"),
                               omega if omega is not None else e.get("omega"))
            if errs:
                bad += 1
                if bad <= 5:
                    print("  BAD", name, e["n"], errs)
        total_bad += bad
        print(f"{name}: {len(entries)} entries, {bad} bad")

    d = json.loads((z / "part1_omega3_4_opans.json").read_text())
    report("omega3", d["omega_3_opans"], 3)
    report("omega4", d["omega_4_opans"], 4)
    d = json.loads((z / "part1_omega5_concrete_697.json").read_text())
    report("omega5 concrete", d["concrete_witnesses"], 5)
    d = json.loads((z / "part1_odd_abundant_15_witnesses.json").read_text())
    # the first 15 odd abundant numbers need not be primitive: check only the witnesses
    bad = 0
    for e in d["first_15_odd_abundant_witnesses"]:
        n = int(e["n"])
        w = [int(x) for x in e["witness_divisors"]]
        sig = 1
        for p, k in e["factors"]:
            sig *= sigma_pp(int(p), int(k))
        if sum(w) != sig - 2 * n or len(set(w)) != len(w) or any(x >= n or n % x for x in w):
            bad += 1
    total_bad += bad
    print(f"odd abundant 15: {len(d['first_15_odd_abundant_witnesses'])} entries, {bad} bad")

    sample = [json.loads(l) for l in (z / "part1_opan6_concrete_sample.jsonl").open()]
    report("OPAN(6) concrete sample", sample, 6)
    print("  distinct n in OPAN(6) sample:", len({e["n"] for e in sample}))

    d = json.loads((z / "part1_3nmid_omega7_229_opans.json").read_text())
    report("3nmid omega7 (229)", d["opans"], 7)
    theirs = {tuple((int(p), int(e)) for p, e in o["factors"]) for o in d["opans"]}
    ours = set()
    for line in (repo / "notes/data/coprime3-omega7-witnesses.txt").read_text().splitlines():
        if line.startswith("#") or "|" not in line:
            continue
        parts = line.split("|")
        ps = [int(x) for x in parts[0].split()]
        es = [int(x) for x in parts[1].split()]
        ours.add(tuple(zip(ps, es)))
    print(f"229 comparison: ours={len(ours)} theirs={len(theirs)} common={len(ours & theirs)} "
          f"only_ours={len(ours - theirs)} only_theirs={len(theirs - ours)}")
    if ours != theirs:
        total_bad += 1

    # depth-4 task file: counts only (the certificates themselves are the third party's claims)
    n_tasks = 0
    status = {}
    for line in (z / "part1_opan6_d4_tasks.jsonl").open():
        t = json.loads(line)
        n_tasks += 1
        status[t.get("status")] = status.get(t.get("status"), 0) + 1
    print("depth-4 tasks:", n_tasks, status)
    print("RESULT:", "OK" if total_bad == 0 else f"{total_bad} problems")


if __name__ == "__main__":
    main()
