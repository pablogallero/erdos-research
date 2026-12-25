# Diamond-saturated families without the empty set and the full set have at least 9n/8 members

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-25.
> The theorem is checked by Lean (`ErdosResearch/DiamondInteriorLinear.lean`, theorem `nine_mul_le`, no `sorry`, standard axioms;
> output in `notes/data/diamond-lean-check.txt`).
> The text below is the same proof in prose. The names in `code` are the Lean lemmas.

## 1. Result

A family `F` of subsets of `[n]` is *diamond-saturated* if it contains no four members `a ⊂ b, c ⊂ d` with `b`, `c` incomparable (an induced diamond),
but adding any other subset of `[n]` creates such a diamond.

Ivan and Jaffe [1] proved that `|F| ≥ n + 1`, and that this is best possible. All families of that size contain `∅` or `[n]`.
They conjecture that a family with neither of them (we call it *interior*) has at least `2n − c` members, for a constant `c`.
Eriksson [2] claims the bound `n + 2` for `n ≥ 3` and lists the rest as open.

**Theorem.** Every interior diamond-saturated family of subsets of `[n]` has at least `9n/8` members.

We know no earlier bound of the form `(1 + ε)n`. The value `2n` is reached for every `n ≥ 3`, so the constant `9/8` is probably far from the truth.

## 2. Notation and what is used

`F` is an interior saturated family. `p + i` and `p − i` add and remove one point. `𝒜` is the family of minimal members.
`W` is the set of points in no minimal member, and `w = |W|`. `w'` is the number of points that lie in all maximal members.
A *bottom* is a set that is the lowest set of a diamond whose other three sets are in `F`. `ℳ` is the family of the middle sets of the diamonds over maximal bottoms.

Four facts from the first part of the work. The first two are variants of steps of [1].

- **(E)** For `i ∈ W` and `A ∈ 𝒜` there is `Y ∈ F` with `A ⊆ Y`, `i ∉ Y` and `Y + i ∈ F` (`exists_edge`).
- **(C)** `|𝒜| + |ℳ| + w ≥ n + 1` (`count_all` with `hasPair`). Every member of `ℳ` contains `W`, and is not a maximal member.
- **(U)** Let `f ∈ F`, and let `S = f ∪ V ∉ F` with `∅ ≠ V ⊆ W`. If `S` is inside a member, there are members `f ⊂ d ⊂ z` with `S ⊂ z` and `d`, `S` incomparable (`exists_incomparable_above`).
- **(T)** `2|F| ≥ 3n + 2 − w − w'` (`three_mul_le`).

We also use all the time that two members with a common member below and a common member above are comparable, because otherwise they form a diamond (`comparable`).

**Proposition.** If `|F| = n + k`, then `w ≤ 3k + 1` (`card_unc_le`).

*The theorem follows.* The complements of the members form an interior saturated family too, so `w' ≤ 3k + 1`. By (T), `2n + 2k ≥ 3n + 2 − 2(3k + 1)`, that is `n ≤ 8k`.

## 3. The count

A member `p` is a *top in direction* `i ∈ W` if `i ∈ p` and `p − i ∈ F`. It is so in at most one direction: if also `p − j ∈ F`, take a minimal member `A ⊆ p`.
It contains neither `i` nor `j`, so `A, p − i, p − j, p` is a diamond. The members that are not tops are called *roots*. Minimal members are roots.
By (E), every direction has a top. Call `i` *single* if it has exactly one, and write `Y_i`, `Y_i + i` for its only edge. By (E), `Y_i` contains all minimal members.

Fix `i₀ ∈ W`. Let `P` be a member that contains `W`. Go down from `P`, removing points of `W` one at a time inside `F`, until a root or a top in direction `i₀` is reached; call it `X`.
Then `X ∪ W = P`, so different `P` give different `X`. No single point `l` was removed on the way: otherwise `P ⊇ Y_l`, so `P` would contain all minimal members and `W`, and `P = [n]`.
So if `X` is a root, it contains all single points, and `X ∪ W ∈ F`. It is not minimal, since it contains `i₀`.

Let `e` be the number of *extra roots*: non-minimal roots `p` that miss a single point or have `p ∪ W ∉ F`. Let `f` be the number of members outside `ℳ` that contain `W`.
Let `m` be the number of points of `W − i₀` that are not single. Adding minimal members, tops and other roots, and using (C):

`|F| ≥ |𝒜| + (w − 1 + m) + |ℳ| + f + e ≥ n + e + f + m.`  (`card_extra`)

So `e + f + m ≤ k`. If some point is single, choose it as `i₀`; then `w = s + m`, with `s` the number of single points. We show `s ≤ 3e + f + 1`. If no point is single, `w ≤ m + 1` and we are done.

## 4. Single points

Let `i` be single and let `p` be a member with `i ∉ p`.

**(a)** *If `p` is inside a member that contains `i`, then `p ⊆ Y_i`* (`One.subset`). Take `X ⊇ p` maximal among the members without `i` that lie in a member with `i`.
If `X + i ∈ F`, then `X = Y_i`. If not, (U) gives members `X ⊂ d ⊂ z` with `i ∈ z` and `d ⊉ X + i`, so `i ∉ d`, against the choice of `X`.

**(b)** *If `p ⊄ Y_i`, some member `q` has `i ∈ q ⊆ p + i`* (`One.exists_below`). By (a), no member contains `p + i`. So `p + i` is the top of a diamond whose other sets `a, q, r` are in `F`.
If neither `q` nor `r` contains `i`, both are inside `p`, and `a, q, r, p` is a diamond in `F`.

**(c)** *Let `i ≠ j` be single, `i ∉ Y_j` and `j ∉ Y_i`. Let `A` be a minimal member inside some `P ∈ ℳ`. Then there is a member `X ⊇ A`, without `i` and `j`, with `X + i + j ∈ F`* (`exists_pair_member`).
Take `X ⊇ A` maximal among the members without `i`, `j` that lie in a member with both. If `X + i + j ∉ F`, (U) gives `X ⊂ d ⊂ z` with `i, j ∈ z`, and `d` misses `i` or `j`. By the choice of `X` it contains one of them.
If `i ∈ d` and `j ∉ d`, then `d ⊆ Y_j` by (a), so `i ∈ Y_j`. The other case is the same.

A set `R` of single points is a *clique* if for any two `i, j ∈ R` we have `i ∈ Y_j` or `j ∈ Y_i`.

## 5. A clique has at most 2e + 1 points

**Step 1: at most `e` maximal members `z` miss only points of the clique `R`** (`Clique.card_max_le`). Such a `z` contains all minimal members.
Go down from `z` to a root `r(z)`, removing points of `W`. The root still contains all minimal members. There are at least two of these, so it is not minimal.
It misses a single point, because `z` does. So it is an extra root.
If `r(z) = r(z')` with `z ≠ z'`, let `X` be a maximal member with `r(z) ⊆ X ⊆ z ∩ z'`. On the way to `z` and to `z'` there are next steps `X + l ⊆ z` and `X + l' ⊆ z'` in `F`.
By the choice of `X`, `l ∉ z'` and `l' ∉ z`, so `l, l' ∈ R` and `l ≠ l'`. Both are single, so `Y_l = X = Y_{l'}`. Then `l ∉ Y_{l'}` and `l' ∉ Y_l`, and `R` is not a clique.

**Step 2.** For each such `z` remove from `R` one point that `z` misses. A clique `R'` is left, with `|R'| ≥ |R| − e`, and no member contains the complement of `R'`: a maximal one would be one of the `z`.

**Step 3: some member `p` misses all of `R'` and satisfies `p ⊄ Y_i` for every `i ∈ R'`** (`Clique.exists_blocked`). The complement of `R'` lies in no member, so it is the top of a diamond `a ⊂ p, q`.
If the claim fails, `p ⊆ Y_i` and `q ⊆ Y_j` for some `i, j ∈ R'`. If `i ∈ Y_j`, then `q ⊆ Y_j` and (a) give `q ⊆ Y_i`, so `a, p, q, Y_i` is a diamond. The case `j ∈ Y_i` is the same, and `i = j` is clear.

**Step 4: `|R'| ≤ e + 1`** (`Clique.card_le_of_no`). For each `i ∈ R'`, (b) gives a member `q_i` with `i ∈ q_i ⊆ p + i`. Go down from `q_i` to a root `r_i`.
If `i` is removed on the way, then `Y_i ⊆ p`. This happens for at most one `i`: for two of them, `i ∈ Y_j ⊆ p` or `j ∈ Y_i ⊆ p`, but `p` misses `R'`.
For the others, `r_i` contains `i` and no other point of `R'`. So these roots are different, and if `|R'| ≥ 2` they are extra roots.

## 6. From a clique to all single points

Let `R` be a maximal clique. For each single point `x ∉ R` there is `j ∈ R` with `x ∉ Y_j` and `j ∉ Y_x`. Use (c) with one fixed `A` to get `X_x` and `c_x = X_x + x + j ∈ F`.

- *Different `x` give different `c_x`.* If `c_x = c_y`, then `X_x` and `X_y` are comparable and have the same size, so they are equal. Then `y ∈ {x, j}`, and `y ∉ R`.
- *`c_x` is a root.* Suppose `c_x − l ∈ F` with `l ∈ W`. If `l = x`, then `X_x + j` is the lower end of an edge of `x`, so `j ∈ Y_x`. The case `l = j` is the same. If `l ∈ X_x`, then `X_x` and `c_x − l` are not comparable.

At most `e` of the `c_x` are extra roots. Each of the others contains all single points and has `c_x ∪ W ∈ F`. Let `Z_x` be a maximal member that contains `c_x ∪ W`. It is not in `ℳ`, so there are at most `f` such sets.
They are different: if `Z_x = Z_y`, then `c_x` and `c_y` are comparable, say `c_x ⊆ c_y`. Now `X_y` and `c_x` are comparable. Since `y ∈ c_x`, we get `X_y ⊆ c_x`. As `c_x` contains the single points `y` and its partner, `c_y ⊆ c_x`. So `c_x = c_y` and `x = y`.

In total `s ≤ (2e + 1) + e + f`, which proves the Proposition. ∎

## 7. What is open

- The conjecture `|F| ≥ 2n − c`. For `n ≤ 7` a SAT solver finds minimum exactly `2n` (`notes/diamond-saturation.md`; no proof checked).
- In all our examples `|F| ≥ n + w + w' + 3`. Together with (T) this would give `|F| ≥ 4n/3`.
- The three groups of extra roots (Step 1, Step 4 and Section 6) are counted as if they could coincide. If they never do, `w ≤ k + 1` and `|F| ≥ 5n/4`.

## References

1. M.-R. Ivan, S. Jaffe, *The Exact Saturation Number for the Diamond*, arXiv:2604.06521 (2026).
2. L. Eriksson, *Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids*, Zenodo, doi:10.5281/zenodo.24658509 (2026), not refereed.
