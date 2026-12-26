# Saturated families for the N poset have at least n + 1 members (draft)

*Status: draft of 2026-12-26 (session 266). The Theorem and the Corollary are **proved in Lean** (`NPoset.exists_pair` and `NPoset.add_one_le_card` in `ErdosResearch/NPosetSaturation.lean`; no `sorry`, standard axioms; output in `notes/data/vhat-lean-check.txt`). The Lean proof follows this one, but splits a series sum into two parts instead of all its blocks. This text has not been reviewed by a person or sent to anybody. The Theorem was also tested on about 5.8 million random `N`-saturated families with `n ≤ 7`: no failure.*

`N` is the poset on `a, b, c, d` with `a < c`, `b < c`, `b < d` and no other relation. A family `F` of subsets of `[n]` is *`N`-saturated* if it has no induced copy of `N` and `F ∪ {X}` has one for every other `X ⊆ [n]`.
Ivan and Wang (arXiv:2511.08965) proved `(n + 6)/4 ≤ sat*(n, N) ≤ 2n`.

**Theorem.** Let `F` be `N`-saturated. For every `i ∈ [n]` there is a set `S` with `i ∉ S` and `S, S ∪ {i} ∈ F`.

**Corollary.** `sat*(n, N) ≥ n + 1`. *Proof.* For each `i` choose such an `S` and join `S` to `S ∪ {i}`. In a cycle each label `i` would be crossed an even number of times, but every label is used once. So `n` edges form a forest on the vertex set `F`, and `|F| ≥ n + 1`. ∎ (Ivan and Wang end their proof with this graph.)

## Two standard facts

1. A finite poset with at least two points and no induced `N` is either disconnected (as a comparability graph), or a *series sum* `H_1 < H_2 < … < H_s`, `s ≥ 2`: every point of `H_j` is below every point of `H_{j+1}`, and each block `H_j` is one point or disconnected.
2. Series sums and disjoint unions of `N`-free posets are `N`-free, because `N` is neither a series sum nor a disjoint union of smaller posets.

## The lemma

Fix `i`. A set is *in* if it contains `i`, and *out* otherwise. Let `Π ⊆ F` be nonempty.
- `Π` is *good below* `R ∈ F` if its members are proper subsets of `R` and, for every `X ∉ Π` with `X ⊊ R` that contains a member of `Π`, the family `Π ∪ {X}` has an `N`.
- `Π` is *good above* `P ∈ F` if its members properly contain `P` and, for every `X ∉ Π` with `P ⊊ X` that is contained in a member of `Π`, the family `Π ∪ {X}` has an `N`.

**Lemma.** Let `Π` be good below `R` or good above `R`, with at least one in set and at least one out set. Then there is `S` with `i ∉ S` and `S, S ∪ {i} ∈ Π ∪ {R}`.

*Proof.* Induction on `|Π|`. Taking complements exchanges the two kinds of "good" and in with out, and `N` is its own dual, so let `Π` be good below `R`. Then `i ∈ R`.

**Case 1: no component of `Π` has both in and out sets.** Then no in set is comparable to an out set. Let `X = R ∖ {i}`. It contains every out set of `Π`. It contains no in set, and it is inside no in set `T`, because then `T` would contain an out set. So `Π ∪ {X}` is the disjoint union of the in sets and of (the out sets) `< X`, or `X` is already in `Π`. If `X ∉ Π`, this family is `N`-free, against "good". So `X ∈ Π`, and `S = R ∖ {i}`.

**Case 2: some component `K` of `Π` has both** (`K = Π` is allowed). By fact 1, `K = H_1 < … < H_s` with `s ≥ 2`.

(∗) *If `X ∉ Π` and `B ⊆ X ⊆ T` with `B, T ∈ K`, then `K ∪ {X}` has an `N`.* Indeed `X ⊊ R`, so `Π ∪ {X}` has one. A member of another component is not comparable to `X`, since it would be comparable to `T` or to `B`. So `Π ∪ {X}` is the disjoint union of `K ∪ {X}` and the other components.
In particular, a set `X` with `∪H_j ⊆ X ⊆ ∩H_{j+1}` is always in `Π`: otherwise `K ∪ {X}` would be a series sum of `N`-free posets.

Let `j` be the first index such that `H_j` has an in set. All sets of `H_{j+1}, …, H_s` are in.

- *`H_j` has no out set.* Then `j ≥ 2`, and `H_{j−1}` has only out sets. Let `S = ∪H_{j−1}`. Then `i ∉ S` and `S ∪ {i} ⊆ ∩H_j`, so `S` and `S ∪ {i}` are in `Π` by the last remark.
- *`H_j` has both, and `j < s`.* `H_j` has more than one point, so it is disconnected and has no greatest member. Let `R' = ∩H_{j+1}`. It is in `Π`; it is not in `H_j`, so it is the least member of `H_{j+1}`. Then `H_j` is good below `R'`: let `X ∉ H_j` with `B ⊆ X ⊊ R'`, `B ∈ H_j`.
  There are no members of `K` between `B` and `R'` outside `H_j`, so `X ∉ Π`, and `K ∪ {X}` has an `N` by (∗). If `H_j ∪ {X}` were `N`-free, `K ∪ {X} = H_1 < … < H_j ∪ {X} < H_{j+1} < …` would be too. By induction for `H_j` and `R'` we are done.
- *`H_j` has both, and `j = s`.* `H_s` is disconnected and has no least member. Let `P' = ∪H_{s−1}`. As before, `P' ∈ Π` is the greatest member of `H_{s−1}`. Then `H_s` is good above `P'`: a set `X ∉ H_s` with `P' ⊊ X ⊆ T`, `T ∈ H_s`, is not in `Π`, and (∗) applies in the same way. By induction for `H_s` and `P'` we are done. ∎

## Proof of the Theorem

`∅` and `[n]` are comparable to every set, and no point of `N` is comparable to the other three. So `∅, [n] ∈ F`, and they are in no copy of `N`. In general, a set comparable to every member of `F` is in `F`. Let `n ≥ 2` (`n = 1` is clear) and `Π = F ∖ {∅, [n]}`.
- If `Π` has no out set, `{i}` is comparable to every member, so `{i} ∈ F`, and `S = ∅`.
- If `Π` has no in set, `[n] ∖ {i}` is comparable to every member, and `S = [n] ∖ {i}`.
- Otherwise `Π` is good below `[n]`: a set `X ∉ Π` with `X ⊊ [n]` that contains a member of `Π` is not in `F`, so `F ∪ {X}` has an `N`, and that copy uses neither `∅` nor `[n]`. The Lemma gives `S`. ∎

## References

- M.-R. Ivan, N. Wang, *Linear saturation for N via butterflies*, arXiv:2511.08965.
