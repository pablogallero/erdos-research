#!/usr/bin/env python3
"""Differential test of Kawane's Pareto leaf enumeration (session 209).

Port, line by line and in exact rationals, of `certify_fixed_6prime_pareto` from Kawane's
`verify_part1_opan6_full.cpp` (v3 zip, SHA-256 e20ba5ba...a50be): `min_e_for_A` (l. 895-915),
`find_minA_fixed` (l. 921-991) and `enum_pareto` (l. 996-1145), without the pseudoperfection
check of the leaves (a separate lemma) and with the 768-bit overflow guards dropped (exact ints).

What is tested (the soundness the closure needs): for a sliver family
    F = { prod_i p_i^{e_i} * p6^{e6} : fixed i -> e_i = e_min_i ; ray i -> e_i in e_min_i + 2N ; e6 >= 1 },
entered, as in the C++ (l. 1188), only when ub = prod(fixed: sigma(p^e)/p^e, ray: p/(p-1)) < 2,
every ABUNDANT member of F (sigma(N) > 2N) must be a multiple, inside F, of some enumerated leaf
(componentwise >=), so that a pseudoperfect leaf covers it. Brute force over all members of F with
ray exponents <= e_min + 2*RCAP and e6 <= E6CAP. It also checks that every leaf is abundant and
that the enumerator reports ok_all (no budget/cap give-up) on these small cases.

Instances: random 5-prime supports (odd primes, 1..3 rays) with ub < 2 and p6 in the sliver
(ub*p6/(p6-1) > 2), plus a negative control (a mutated enumerator that drops the e_hi bound
by one step at each ray, when a leaf survives) which must be caught.

Usage: python3 -I scripts/kawane_v3_check/pareto_port_check.py [N_INSTANCES] [SEED] [rich]
(rich: only 2-3 rays, ub > 1.995 and the largest p6 of the sliver, so that the p^inf sub-calls record several leaves)
Exit 0: all instances pass, every mutant that changes the leaves is caught, and at least one mutant applied;
2: otherwise (failures printed).
"""
import random
import sys
from fractions import Fraction as Fr

TWO = Fr(2)


def I_pe(p, e):
    """sigma(p^e)/p^e as a Fraction."""
    pe = p ** e
    return Fr((p ** (e + 1) - 1) // (p - 1), pe)


def min_e_for_A(p, e_min, step, A):
    # l. 895-915: first e (e_min, e_min+step, ...) with (A.num - 2 A.den) * p^(e+1) > A.num,
    # i.e. (A - 2) p^(e+1) > A  <=>  A (1 - p^-(e+1)) > 2.
    for e in range(e_min, 251, step):
        if (A - 2) * Fr(p) ** (e + 1) > A:
            return e
    return -1


def certify_pareto(sfac, p6, mutate=False, mut_max=False):
    """Returns (ok_all, leaves). sfac = [(p, e_min, is_inf)] * 5. leaves = list of exponent 6-tuples."""
    full = list(sfac) + [(p6, 1, True)]
    steps = [2 if full[i][2] else 0 for i in range(5)] + [1]
    suf_inf = [None] * 7
    suf_inf[6] = Fr(1)
    for i in range(5, -1, -1):
        p, em, _ = full[i]
        suf_inf[i] = suf_inf[i + 1] * (Fr(p, p - 1) if steps[i] > 0 else I_pe(p, em))
    leaves = []
    if not suf_inf[0] > 2:
        return True, leaves

    def find_minA_fixed(idx, cur, st):
        # st = [found, bestA]
        if idx == 6:
            if cur > 2 and (not st[0] or (cur > st[1] if mut_max else cur < st[1])):
                st[0], st[1] = True, cur
            return True
        if not cur * suf_inf[idx] > 2:
            return True
        p, emin, _ = full[idx]
        step = steps[idx]
        if step == 0:
            nxt = cur * I_pe(p, emin)
            if idx < 5 and nxt >= 2:
                return True
            return find_minA_fixed(idx + 1, nxt, st)
        if idx == 5:
            for e in range(1, 161):
                cand = cur * I_pe(p, e)
                if cand > 2:
                    if not st[0] or (cand > st[1] if mut_max else cand < st[1]):
                        st[0], st[1] = True, cand
                    return True
            return False
        c_inf = cur * Fr(p, p - 1)
        e_hi = 200
        bounded_by_ge2 = True
        if c_inf < 2:
            bounded_by_ge2 = False
            sub = [False, Fr(0)]
            if not find_minA_fixed(idx + 1, c_inf, sub):
                return False
            if not sub[0]:
                return True
            e_hi = min_e_for_A(p, emin, step, sub[1])
            if e_hi < 0:
                return False
        e = emin
        while e <= e_hi:
            nxt = cur * I_pe(p, e)
            if nxt >= 2:
                return True
            if not find_minA_fixed(idx + 1, nxt, st):
                return False
            if e + step > e_hi:
                return not bounded_by_ge2
            e += step
        return not bounded_by_ge2

    state = {"ok": True, "budget": 0, "mutated": False}
    chosen = [0] * 6

    def enum_pareto(idx, cur):
        if not state["ok"]:
            return
        state["budget"] += 1
        if state["budget"] > 500000:
            state["ok"] = False
            return
        if not cur * suf_inf[idx] > 2:
            return
        p, emin, _ = full[idx]
        step = steps[idx]
        if idx == 5:
            for e6 in range(1, 161):
                cand = cur * I_pe(p, e6)
                if cand > 2:
                    chosen[5] = e6
                    m5_ab = 1
                    for j in range(5):
                        m5_ab *= I_pe(full[j][0], chosen[j])
                    if m5_ab >= 2:      # l. 1039: prefix non-deficient, no leaf
                        return
                    leaves.append(tuple(chosen))
                    return
            state["ok"] = False
            return
        if step == 0:
            chosen[idx] = emin
            nxt = cur * I_pe(p, emin)
            if nxt >= 2:
                return
            enum_pareto(idx + 1, nxt)
            return
        c_inf = cur * Fr(p, p - 1)
        e_hi = 200
        bounded_by_ge2 = True
        if c_inf < 2:
            bounded_by_ge2 = False
            sub = [False, Fr(0)]
            if not find_minA_fixed(idx + 1, c_inf, sub):
                state["ok"] = False
                return
            if not sub[0]:
                return
            e_hi = min_e_for_A(p, emin, step, sub[1])
            if e_hi < 0:
                state["ok"] = False
                return
            if mutate and e_hi - step >= emin:   # negative control: stop one step early
                e_hi -= step
                state["mutated"] = True
        hit_ge2 = False
        e = emin
        while e <= e_hi:
            nxt = cur * I_pe(p, e)
            if nxt >= 2:
                hit_ge2 = True
                break
            chosen[idx] = e
            enum_pareto(idx + 1, nxt)
            if not state["ok"] or e + step > e_hi:
                break
            e += step
        if bounded_by_ge2 and not hit_ge2:
            state["ok"] = False

    enum_pareto(0, Fr(1))
    if mutate:
        return state["ok"] and state["mutated"], leaves
    if mut_max:
        return state["ok"], leaves
    return state["ok"], leaves


def brute_members(sfac, p6, rcap, e6cap):
    """All abundant members of the family within caps, as exponent 6-tuples."""
    ranges = []
    for p, em, inf in sfac:
        ranges.append([em + 2 * k for k in range(rcap + 1)] if inf else [em])
    ranges.append(list(range(1, e6cap + 1)))
    out = []

    def rec(i, vec, val):
        if i == 6:
            if val > 2:
                out.append(tuple(vec))
            return
        p = sfac[i][0] if i < 5 else p6
        for e in ranges[i]:
            rec(i + 1, vec + [e], val * I_pe(p, e))

    rec(0, [], Fr(1))
    return out


def covered(member, leaves):
    return any(all(l[i] <= member[i] for i in range(6)) for l in leaves)


ODD_PRIMES = [p for p in range(3, 4000) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def random_instance(rng, rich=False):
    tight = rich or rng.random() < 0.5  # half of the instances: ub > 1.99 (large p6, high ray exponents)
    thr = Fr(399, 200) if rich else Fr(199, 100)
    for _ in range(200000):
        ps = sorted(rng.sample(ODD_PRIMES[:60], 5))
        nray = rng.choice([2, 3] if rich else [1, 2, 2, 3, 3])
        rays = set(rng.sample(range(5), nray))
        sfac = []
        ub = Fr(1)
        for i, p in enumerate(ps):
            em = rng.choice([1, 1, 2, 2, 3, 4])
            inf = i in rays
            sfac.append((p, em, inf))
            ub *= Fr(p, p - 1) if inf else I_pe(p, em)
        if not ub < 2 or ub < (thr if tight else Fr(39, 20)):
            continue
        # sliver for p6: ub * p6/(p6-1) > 2  <=>  p6 < ub/(ub-... ) ; p6 > max prime
        cands = [q for q in ODD_PRIMES if q > ps[-1] and ub * Fr(q, q - 1) > 2]
        if not cands:
            continue
        return sfac, (cands[-1] if rich or rng.random() < 0.5 else rng.choice(cands)), ub
    return None


def main():
    n_inst = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 209
    rich = len(sys.argv) > 3 and sys.argv[3] == "rich"
    rng = random.Random(seed)
    RCAP, E6CAP = 12, 24
    n_ok = n_members = n_leaves = 0
    caught = 0
    mutant_tested = 0
    fails = []
    multi = maxl = maxre = 0
    caught2 = mut2 = 0
    for k in range(n_inst):
        inst = random_instance(rng, rich)
        if inst is None:
            continue
        sfac, p6, ub = inst
        ok, leaves = certify_pareto(sfac, p6)
        members = brute_members(sfac, p6, RCAP, E6CAP)
        n_members += len(members)
        n_leaves += len(leaves)
        multi += len(leaves) >= 2
        maxl = max(maxl, len(leaves))
        for l in leaves:
            for i in range(5):
                if sfac[i][2]:
                    maxre = max(maxre, l[i])
        bad_leaf = [l for l in leaves if not
                    (lambda v: v > 2)(eval_vec(sfac, p6, l))]
        unc = [m for m in members if not covered(m, leaves)]
        if not ok or bad_leaf or unc:
            fails.append((sfac, p6, ok, bad_leaf[:3], unc[:3]))
        else:
            n_ok += 1
        # negative control on instances where some ray bound is active
        m2ok, m2leaves = certify_pareto(sfac, p6, mut_max=True)
        if m2ok and set(m2leaves) != set(leaves):
            mut2 += 1
            if any(not covered(m, m2leaves) for m in members):
                caught2 += 1
        mok, mleaves = certify_pareto(sfac, p6, mutate=True)
        if mok and mleaves and set(mleaves) != set(leaves):
            mutant_tested += 1
            if any(not covered(m, mleaves) for m in members):
                caught += 1
    print(f"negative control 2 (find_minA_fixed keeps the MAX instead of the min, so sb is too big): {caught2} caught / {mut2} instances where it changes the leaves")
    print(f"instances with >= 2 leaves: {multi}; max leaves in one instance: {maxl}; max ray exponent in a leaf: {maxre}")
    print(f"instances passed: {n_ok} / {n_ok + len(fails)}; abundant members checked (within caps): {n_members}; leaves: {n_leaves}")
    print(f"negative control (enum_pareto's e_hi one step lower at each ray, leaves still non-empty): {caught} caught / {mutant_tested} instances where it changes the leaves")
    for f in fails[:10]:
        print("FAIL", f)
    if fails or caught < mutant_tested or caught2 < mut2 or mutant_tested + mut2 == 0:
        sys.exit(2)
    sys.exit(0)


def eval_vec(sfac, p6, vec):
    v = Fr(1)
    for i in range(5):
        v *= I_pe(sfac[i][0], vec[i])
    return v * I_pe(p6, vec[5])


if __name__ == "__main__":
    main()
