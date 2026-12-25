# Diamond-saturated families without the empty set and the full set have at least 4n/3 members

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-25.
> The theorem is checked by Lean (`ErdosResearch/DiamondInteriorThird.lean`, theorem `four_mul_le`, no `sorry`, standard axioms;
> output in `notes/data/diamond-lean-check.txt`).
> The text below is the same proof in prose. The names in `code` are the Lean lemmas.

## 1. Result

A family `F` of subsets of `[n]` is *diamond-saturated* if it contains no four members `a ⊂ b, c ⊂ d` with `b`, `c` incomparable (an induced diamond),
but adding any other subset of `[n]` creates such a diamond.

Ivan and Jaffe [1] proved that `|F| ≥ n + 1`, and that this is best possible. All families of that size contain `∅` or `[n]`.
They conjecture that a family with neither of them (we call it *interior*) has at least `2n − c` members, for a constant `c`.
Eriksson [2] claims the bound `n + 2` for `n ≥ 3` and lists the rest as open.

**Theorem.** Every interior diamond-saturated family of subsets of `[n]` has at least `4n/3` members.

We know no earlier bound of the form `(1 + ε)n`. The value `2n` is reached for every `n ≥ 3`, so the constant `4/3` is probably not the truth.

## 2. Notation and what is used

`F` is an interior saturated family with `|F| = n + k`. We must show `n ≤ 3k`. `p + i` and `p − i` add and remove one point.
The complements of the members form an interior saturated family too; "dual" means the same statement for it.

- `𝒜` and `𝒵` are the families of minimal and of maximal members. If some member is in both, `|F| ≥ 2n + 1` (`two_mul_add_one_le_of_isolated`), so from now on `𝒜 ∩ 𝒵 = ∅`.
- `W` is the set of points in no minimal member, and `w = |W|`. Dually, `W'` is the set of points that lie in all maximal members, and `w' = |W'|`.
- A *bottom* is a set that is the lowest set of a diamond whose other three sets are in `F`. `ℳ` is the family of the middle sets of the diamonds over maximal bottoms.
  `ℋ` is the dual family: the middle sets of the diamonds under minimal tops.

What is used from the first part of the work (`DiamondInterior.lean`; the first two items are variants of steps of [1]):

- **(E)** For `i ∈ W` and `A ∈ 𝒜` there is `Y ∈ F` with `A ⊆ Y`, `i ∉ Y` and `Y + i ∈ F` (`exists_edge`).
- **(C)** `|𝒜| + |ℳ| + w ≥ n + 1` (`count_all` with `hasPair`), and `|𝒜 ∪ ℳ| + max(w, 1) ≥ n + 1` (`card_lower'`).
  Every member of `ℳ` contains `W`, and is not a maximal member. Dually, every member of `ℋ` misses `W'`, and is not a minimal member.
- **(D)** If `ℳ ∩ ℋ = ∅`, then `|𝒜 ∪ ℳ| + |𝒵 ∪ ℋ| ≤ |F|` (`card_lower_add_upper`).
- **(U)** Let `f ∈ F`, and let `S = f ∪ V ∉ F` with `∅ ≠ V ⊆ W`. If `S` is inside a member, there are members `f ⊂ d ⊂ z` with `S ⊂ z` and `d`, `S` incomparable (`exists_incomparable_above`).

We also use all the time that two members with a common member below and a common member above are comparable, because otherwise they form a diamond (`comparable`).
In particular, if `X ∈ F` and `i ≠ j`, two members `X + i` and `X + j` do not lie in one member (`not_insert_insert`).

## 3. The count

A member `p` is a *top in direction* `i ∈ W` if `i ∈ p` and `p − i ∈ F`. It is so in at most one direction: if also `p − j ∈ F`, take a minimal member `A ⊆ p`.
It contains neither `i` nor `j`, so `A, p − i, p − j, p` is a diamond. The members that are not tops are called *roots*. Minimal members are roots.
From any member we can *go down* to a root, removing points of `W` one at a time inside `F`.

**(R)** *Suppose we go down from a member `z` to the root `r`, and `q` is a member with `r ⊊ q ⊆ z`. Then `q` is not a root* (`Reach.not_root`). Let `U` be maximal among the members with `r ⊆ U ⊊ q`.
On the way to `z` there is a next step: a member `U + l ⊆ z` with `l ∈ W \ U` (`Reach.next`). It is comparable to `q`, and by the choice of `U` it is not strictly inside `q`. So `q ⊆ U + l`, that is, `q = U + l`, and `q − l = U ∈ F`.

Let `t_i` be the number of tops in direction `i`. By (E), `t_i ≥ 1`. Call `i` *single* if `t_i = 1`, and write `Y_i`, `Y_i + i` for its only edge. By (E), `Y_i` contains all minimal members.
No member contains `W` and all minimal members, since it would be `[n]`. A root is *extra* if it is not minimal, and misses a single point or has `p ∪ W ∉ F`.

Fix `i₀ ∈ W`. For a member `P` that contains `W`, define `X(P)`: if `P` is a root, `X(P) = P`. If not, go down from `P` until a root or a top in direction `i₀` is reached, and call it `X(P)`.
Then `X(P) ∪ W = P`, so different `P` give different `X(P)`. No single point `l` was removed on the way: otherwise `P ⊇ Y_l`, so `P` would contain all minimal members and `W`.
So if `X(P)` is a root, it is not extra. It is not minimal either, since it contains `i₀`.

Five numbers:

- `e`: the extra roots. `f`: the members outside `ℳ` that contain `W`. `x`: the sum of `t_i − 1` over `i ∈ W − i₀`.
- `v`: the roots, neither minimal nor extra, that are not of the form `X(P)`.
- `g`: the tops in direction `i₀` that are maximal members and miss a point of `W`. They are not of the form `X(P)` either: if `X(P)` is maximal, it is `P`, which contains `W`.

There are `|ℳ| + f` members `P`. Adding minimal members, tops and other roots, and using (C):

`|F| ≥ |𝒜| + (w − 1 + x) + |ℳ| + e + f + v + g ≥ n + e + f + x + v + g`,  that is  **(1)** `e + f + x + v + g ≤ k`  (`card_extra_sum`).

Let `m` be the number of points of `W − i₀` that are not single. Each of them has `t_i ≥ 2`, so `m ≤ x`.

## 4. Single points

Let `i` be single and let `p` be a member with `i ∉ p`.

**(a)** *If `p` is inside a member that contains `i`, then `p ⊆ Y_i`* (`One.subset`). Take `X ⊇ p` maximal among the members without `i` that lie in a member with `i`.
If `X + i ∈ F`, then `X = Y_i`. If not, (U) gives members `X ⊂ d ⊂ z` with `i ∈ z` and `d ⊉ X + i`, so `i ∉ d`, against the choice of `X`.

**(b)** *If `p ⊄ Y_i`, some member `q` has `i ∈ q ⊆ p + i`* (`One.exists_below`). By (a), no member contains `p + i`. So `p + i` is the top of a diamond whose other sets `a, q, r` are in `F`.
If neither `q` nor `r` contains `i`, both are inside `p`, and `a, q, r, p` is a diamond in `F`.

**(c)** *Let `i ≠ j` be single, `i ∉ Y_j` and `j ∉ Y_i`. Let `A` be a minimal member inside some `P ∈ ℳ`. Then there is a member `X ⊇ A`, without `i` and `j`, with `X + i + j ∈ F`* (`exists_pair_member`).
Take `X ⊇ A` maximal among the members without `i`, `j` that lie in a member with both. If `X + i + j ∉ F`, (U) gives `X ⊂ d ⊂ z` with `i, j ∈ z`, and `d` misses `i` or `j`. By the choice of `X` it contains one of them.
If `i ∈ d` and `j ∉ d`, then `d ⊆ Y_j` by (a), so `i ∈ Y_j`. The other case is the same.

**(d)** *Going down from `Y_i` leads to an extra root that contains all minimal members* (`exists_low_root`). Only points of `W` are removed, so it still contains them. There are at least two of them, so it is not minimal. It misses the single point `i`.

A set `R` of single points is a *clique* if for any two `i, j ∈ R` we have `i ∈ Y_j` or `j ∈ Y_i`.

## 5. Four lemmas

**Lemma 1** (`exists_clique`). *Every set `T` of single points contains a clique `R` with `|T \ R| ≤ e + f`.*

Let `R` be a maximal clique in `T`. For each `i ∈ T \ R` there is `j ∈ R` with `i ∉ Y_j` and `j ∉ Y_i`. Use (c) with one fixed `A` to get `X_i` and `c_i = X_i + i + j ∈ F`.

- *Different `i` give different `c_i`.* If `c_i = c_l`, then `X_i` and `X_l` are comparable and have the same size, so they are equal. Then `l ∈ {i, j}`, and `l ∉ R`.
- *`c_i` is a root.* Suppose `c_i − l ∈ F` with `l ∈ W`. If `l = i`, then `X_i + j` is the lower end of an edge of `i`, so `j ∈ Y_i`. The case `l = j` is the same. If `l ∈ X_i`, then `X_i` and `c_i − l` are not comparable.

At most `e` of the `c_i` are extra roots. Each of the others contains all single points and has `c_i ∪ W ∈ F`. Let `Z_i` be a maximal member that contains `c_i ∪ W`. It is not in `ℳ`, so there are at most `f` such sets.
They are different: if `Z_i = Z_l`, then `c_i` and `c_l` are comparable, say `c_i ⊆ c_l`. Now `X_l` and `c_i` are comparable. Since `l ∈ c_i`, we get `X_l ⊆ c_i`. As `c_i` contains the single points `l` and its partner, `c_l ⊆ c_i`. So `c_i = c_l` and `i = l`. ∎

**Lemma 2** (`Clique.exists_roots`). *Let `R` be a clique with `Y_i + i ∈ 𝒵` for all `i ∈ R`. Let `r_i` be the root of (d) for `i`. These roots are different for different `i`, and not maximal.*

`r_i` lies in `Y_i`, so it is not maximal. If `r_i = r_j` with `i ∈ Y_j`, then `i ∉ r_i`, so `i` was removed on the way down from `Y_j`. Then `Y_i + i ⊆ Y_j`, but `Y_i + i` is maximal and `Y_j` is not. ∎

**Lemma 3** (`Clique.card_le_or`). *Let `R` be a clique, and suppose there is a single point `i₀`. Then `|R| ≤ e + 1`, or there is a set `𝒴` of `n − w` maximal members, none of which contains all minimal members, with `|R| + 2y ≤ 2e`, where `y` is the number of extra roots in `𝒴`.*

*Step 1.* Let `e₁` be the number of extra roots that contain all minimal members. At most `e₁` maximal members `z` miss only points of `R` (`Clique.card_max_le`).
Such a `z` contains all minimal members. Go down from `z` to a root `r(z)`. It still contains them, there are at least two of them, and it misses a single point because `z` does. So it is an extra root.
If `r(z) = r(z')` with `z ≠ z'`, let `X` be a maximal member with `r(z) ⊆ X ⊆ z ∩ z'`. On the way to `z` and to `z'` there are next steps `X + l ⊆ z` and `X + l' ⊆ z'` in `F`.
By the choice of `X`, `l ∉ z'` and `l' ∉ z`, so `l, l' ∈ R` and `l ≠ l'`. Both are single, so `Y_l = X = Y_{l'}`. Then `l ∉ Y_{l'}` and `l' ∉ Y_l`, and `R` is not a clique.

*Step 2.* For each such `z` remove from `R` one point that `z` misses. A clique `R'` is left, with `|R'| ≥ |R| − e₁`. No member contains the complement of `R'`: a maximal one would be one of the `z`.

*Step 3.* Let `S` be a set that misses `R'` and lies in no member. *Then some member `p ⊆ S` satisfies `p ⊄ Y_i` for every `i ∈ R'`* (`Clique.exists_blocked`). The set `S` is the top of a diamond `a ⊂ p, q`.
If the claim fails, `p ⊆ Y_i` and `q ⊆ Y_j` for some `i, j ∈ R'`. If `i ∈ Y_j`, then `q ⊆ Y_j` and (a) give `q ⊆ Y_i`, so `a, p, q, Y_i` is a diamond. The case `j ∈ Y_i` is the same, and `i = j` is clear.

Given such a `p`, (b) gives for each `i ∈ R'` a member `q_i` with `i ∈ q_i ⊆ p + i`. Go down from `q_i` to a root `c_i`. If `i` is removed on the way, then `Y_i ⊆ p`.
If not, `c_i` contains `i` and no other point of `R'`. So these roots are different for different `i`, and if `|R'| ≥ 2` they are extra.

*Step 4: the first case.* Suppose that for some `u ∉ W` the complement of `R' + u` lies in no member. Take it for `S`. Then `u ∉ p`, but `u ∈ Y_i`, because `u` lies in a minimal member. So `Y_i ⊆ p` never happens, and we get `|R'|` roots `c_i`.
They miss `u` (`Clique.card_le_of_blocked`), so they are not among the `e₁` roots of Step 1. If `|R'| ≥ 2`, then `|R'| ≤ e − e₁` and `|R| ≤ e`. If `|R'| ≤ 1`, then `|R| ≤ e + 1`.

*Step 5: the second case.* If there is no such `u`, then for each `u ∉ W` some maximal member `z_u` contains the complement of `R' + u`. By Step 2, `u ∉ z_u`. So `z_u` does not contain all minimal members.
It contains all other points outside `W`, so different `u` give different `z_u`. Let `𝒴` be the set of these `n − w` members. Its `y` extra roots are not among the `e₁` roots of Step 1, so `y ≤ e − e₁`.

*Claim: `|R'| + y ≤ e`.* We need `|R'|` extra roots outside `𝒴`. An extra root that contains all minimal members is not in `𝒴`; the roots of (d) are of this kind. If `|R'| ≤ 1`, take the one for `i₀`.
If `|R'| ≥ 2`, use Step 3 with the complement of `R'` for `S`. For `i ∈ R'` take `c_i` if it contains `i`. It is not in `𝒴`: suppose `c_i = z_u`. If `u ∈ p`, then `p` contains the complement of `R'`, because `z_u ⊆ p + i` contains all of it except `u`. This is against Step 2.
So `u ∉ p`, and then `p ⊆ z_u ⊆ p + i` with `i ∈ z_u`, so `p + i = z_u ∈ F`. Then `p = Y_i`, against `p ⊄ Y_i`. If `c_i` does not contain `i`, then `Y_i ⊆ p`, and we take the root of (d) for `i`. It lies in `p`, so it contains no point of `R'`.
This happens for at most one `i`: for two of them, `i ∈ Y_j ⊆ p` or `j ∈ Y_i ⊆ p`, but `p` misses `R'`. So the `|R'|` roots are different.

Then `|R| + 2y ≤ e₁ + |R'| + 2y ≤ e₁ + e + y ≤ 2e`. ∎

**Lemma 4** (`exists_count`). *Suppose there is a single point, and take it as `i₀`. Put `c = x + v + g`, so `e + f + c ≤ k`. Let `𝒴` be a set of members outside `𝒜` and `ℳ`, and `y` the number of extra roots in `𝒴`.
Let `s` be the number of single `i` with `Y_i + i ∈ 𝒴`. Then `|𝒴| ≤ s + y + f + 2c`.*

The members of `𝒴` that contain `W` are at most `f`. The tops in `𝒴` in the direction of a single point are `s`. The roots in `𝒴` that are neither extra nor of the form `X(P)` are at most `v`.
Two kinds are left, and both miss a point of `W`: tops in the direction of a point that is not single, and roots `X(P)` that are not extra. In the second kind `X(P) ≠ P`, so `P` is a top. Its direction is not single, because `P` contains `W` and so not all minimal members.
So a member of the second kind can be replaced by `P`, which contains `W` and is not of the first kind. Both kinds together are at most the sum of `t_i` over the points that are not single. Each of these has `t_i ≤ 2(t_i − 1)`, and `i₀` is not one of them, so the sum is at most `2x`. ∎

## 6. The case `ℳ ∩ ℋ ≠ ∅`

Let `P ∈ ℳ ∩ ℋ`. There are a maximal bottom `B ⊂ P` and a minimal top `Y ⊃ P`. We have `W ⊆ P`. For each `i ∈ Y` there is a maximal member `z_i` with `i ∉ z_i ⊇ Y − i`, because `Y` is a minimal top.

**Lemma 5** (`card_top_le`). *`|Y| ≤ |𝒵|`. There is a set `𝒟` of members with `|Y| ≤ k + |𝒟|` that are neither minimal nor maximal, contain a common minimal member, and of which none contains another.*

If `i ≠ j`, then `i ∈ z_j`. So the `z_i` are different, and `|Y| ≤ |𝒵|`. If `W = ∅`, then `|𝒜 ∪ ℳ| ≥ n` by (C), and `𝒵` is disjoint from it. So `|𝒵| ≤ k`, and `𝒟 = ∅` will do. Let `W ≠ ∅`.

For `i ∈ Y \ W`, `z_i` contains `W` and is not in `ℳ`. So `|Y \ W| ≤ f`. For `i ∈ W`, `z_i` misses only the point `i` of `W`. Go down from `z_i` to a root `r_i`. Fix a minimal member `A ⊆ P`. Then `A ⊆ r_i`.

- *`r_i` is not minimal.* Otherwise `r_i = A`, and `Y \ W ⊆ z_i \ W ⊆ A`. So `Y ⊆ A ∪ W ⊆ P`, which is false.
- *`r_i` is extra.* Otherwise `r_i ∪ W ∈ F`. It contains the maximal member `z_i`, so it is `z_i`. But `i ∉ z_i`.

**(S)** *Let `i ≠ j` be in `W`, and let `s` be a member with `r_i ⊆ s ⊆ z_i ∩ z_j`. Then there is a member `X` with `s ⊆ X ⊆ z_i ∩ z_j` and `X + j ∈ F`, `X + j ⊆ z_i`.* Take `X` maximal among the members with `s ⊆ X ⊆ z_i ∩ z_j`.
On the way from `r_i` to `z_i` there is a next step `X + l ⊆ z_i` with `l ∈ W`. By the choice of `X`, `l ∉ z_j`, so `l = j`.

*No three points have the same root.* Suppose `r = r_i = r_j = r_l`. By (S) with `s = r`, for `(i, j)` and `(i, l)`, there are `X ⊆ z_i ∩ z_j` with `X + j ⊆ z_i` and `X' ⊆ z_i ∩ z_l` with `X' + l ⊆ z_i`. They are comparable; say `X ⊆ X'` (the other case is the same with `j` and `l` exchanged).
If `X = X'`, then `X + j` and `X + l` lie in `z_i`, which is impossible. If `X ⊊ X'`, use (S) for `(j, i)` with `s = X`: there is `V ⊇ X` in `z_i ∩ z_j` with `V + i ⊆ z_j`. `V` and `X + j` are comparable, and `j ∉ V`, so `V = X`.
Then `X + i` and `X + j` are members. Both lie in `z_l`, since `X ⊆ X' ⊆ z_l` and `z_l` contains `i` and `j`. This is impossible.

Let `𝒟` be the set of the roots that belong to two points. Then `w ≤ e + |𝒟|` and `|Y| ≤ f + e + |𝒟| ≤ k + |𝒟|`. A root in `𝒟` is not maximal: if `r_i = r_j` is maximal, it is `z_i` and `z_j`.

*No member of `𝒟` contains another.* Suppose `r_i ⊊ q = r_j = r_l` with `j ≠ l`. By (S) with `s = r_i` there are `V ⊆ z_i ∩ z_j` with `V + j ⊆ z_i`, and `U ⊆ z_i ∩ z_l` with `U + l ⊆ z_i`. By (R), `q ⊄ z_i`, so `V` and `U` do not contain `q`.
But `V` and `q` are comparable, both being between `r_i` and `z_j`. So `V ⊆ q`, and in the same way `U ⊆ q`. Hence `V` and `U` miss `j` and `l`. They are comparable; say `V ⊆ U`. `V + j` and `U` are comparable too, both inside `z_i`, and `j ∉ U`. So `U = V`, and `V + j`, `V + l` lie in `z_i`, which is impossible. ∎

**Proposition 1** (`le_of_inM_inM`). *If `ℳ ∩ ℋ ≠ ∅`, then `n ≤ 3k`.*

Lemma 5 for the dual gives `n − |B| ≤ |𝒜|` and a set `𝒟'` with `n − |B| ≤ k + |𝒟'|`; write its members as members of `F`. They lie in a common maximal member. So two common members of `𝒟` and `𝒟'` would be comparable, and there is at most one.
All these members are different from those of `𝒜` and `𝒵`. With `|Y| ≥ |B| + 2`:

`n + k ≥ |𝒵| + |𝒜| + |𝒟| + |𝒟'| − 1 ≥ 2|Y| + 2(n − |B|) − 2k − 1 ≥ 2n − 2k + 3`. ∎

## 7. More members that contain all minimal members

**Lemma 6** (`exists_low`). *If no point is single, then `w ≤ k + 1`. If some point is single, there is a set `𝒢` of at least `w − k` members that contain all minimal members and are not maximal, each of one of two kinds:*
*(α) `p − i ∈ F` for some `i ∈ p`, and `p − i` contains all minimal members too; (β) `p` is a root, and is reached by going down from a maximal member.*

If no point is single, then `w ≤ x + 1 ≤ k + 1`. If not, take a single point as `i₀`, and let `T` be the set of single `i` with `Y_i + i ∈ 𝒵`. Take the clique `R ⊆ T` of Lemma 1. Let `𝒢` consist of the members `Y_i + i` for the single `i ∉ T`, and the roots `r_i` of Lemma 2 for `i ∈ R`.
The first are tops, the second are roots, and in both cases different `i` give different members. So `|𝒢| = s − |T \ R| ≥ s − e − f`, where `s` is the number of single points. Since `w = s + m`, (1) gives `w ≤ |𝒢| + e + f + m ≤ |𝒢| + k`. ∎

Let `𝒢'` be the same for the dual, with its members written as members of `F`. If there are no single points, put `𝒢 = ∅`.

**Lemma 7** (`card_inter_low`). *`𝒢` and `𝒢'` have at most two common members.*

A common member `p` contains all minimal members and lies in all maximal members. So it is comparable to every member (`Trunk.comparable`).

*`p` is not of kind (α) for both.* Suppose `p − i ∈ F` and `p + j ∈ F`, where `p + j` also lies in all maximal members. Then `p + j` is comparable to every member too. So a member without `i` lies in `p − i`, and a member without `j` lies in `p`.
Let `S = [n] − i − j`. If a member contained `S`, it would miss `i` or `j`, so it would lie in `p`. Then `p + j = [n]`, but `[n]` is not a member. So `S` lies in no member, and it is the top of a diamond `a ⊂ x, y`. Now `x` and `y` miss `i`, so they lie in `p − i`, and `a, x, y, p − i` is a diamond in `F`.

*At most one common member is of kind (β) for `F`.* If `p ⊊ q` are two of them, let `z` be the maximal member from which `p` is reached. Then `q ⊆ z`, and by (R) `q` is not a root. The same holds for the dual. ∎

## 8. A special case

**Proposition 2** (`card_unc_add_le_or`). *If there is a single point, then `w + m ≤ 2k + 1`, or `n ≤ 3k`.*

Lemma 1 for all single points gives a clique `R` with `s ≤ |R| + e + f`, so `w ≤ |R| + e + f + m`. If `|R| ≤ e + 1`, then `w + m ≤ 2e + f + 2m + 1 ≤ 2k + 1`.
If not, take `𝒴` from Lemma 3. The members `Y_i + i` contain all minimal members, so they are not in `𝒴`, and Lemma 4 gives `n − w = |𝒴| ≤ y + f + 2c`. With `|R| ≤ 2e − 2y`:

`n ≤ (2e − 2y) + e + f + m + y + f + 2c ≤ 3e + 2f + 3c ≤ 3k`. ∎

**Proposition 3** (`le_of_special`). *Suppose `ℳ ∩ ℋ = ∅`, there is a single point, and some `Q ∈ ℋ` contains all minimal members. Then `n ≤ 3k`.*

*Every point `u ∈ W'` is a point of `W` that is not single.* `Q` misses `W'`, so `u ∉ Q`, and `u` is in no minimal member. Suppose `u` is single. By the dual of (E), each maximal member contains the upper end of an edge in direction `u`. The only one is `Y_u + u`. So all minimal members lie in all maximal members, that is, in `W'`.
But they also lie in `Q`, which misses `W'`. This is impossible, because `∅` is not a member.

So `w' ≤ m`. By (C), its dual and (D), `2n + 2 ≤ n + k + w + max(w', 1)`. If `w + m ≤ 2k + 1`, the right side is at most `n + 3k + 2`, so `n ≤ 3k`. If not, use Proposition 2. ∎

## 9. Proof of the Theorem

By Propositions 1 and 3 we may suppose that `ℳ ∩ ℋ = ∅`, and that if there is a single point, no member of `ℋ` contains all minimal members; and the same for the dual.

*`𝒢` is disjoint from `𝒜`, `ℳ`, `𝒵` and `ℋ`.* Its members contain all minimal members. There are at least two of these, so no member of `𝒢` is minimal. A member of `ℳ` contains `W`, so it does not contain all minimal members. No member of `𝒢` is maximal. The last case is the assumption. The same holds for `𝒢'`.

By (C), its dual and (D), `n + k = |F| ≥ (n + 1 − max(w, 1)) + (n + 1 − max(w', 1)) + |𝒢 ∪ 𝒢'|`.

- If both `F` and the dual have single points, then `max(w, 1) = w ≤ |𝒢| + k`, the same for `w'`, and `|𝒢 ∪ 𝒢'| ≥ |𝒢| + |𝒢'| − 2`. So `n + k ≥ 2n − 2k`.
- If only `F` has them, then `max(w', 1) ≤ k + 1` and `𝒢' = ∅`. So `n + k ≥ 2n + 1 − 2k`. The other case is the same.
- If none has them, then `n + k ≥ 2n − 2k`.

In all cases `n ≤ 3k`, that is, `|F| ≥ 4n/3`. ∎

## 10. The number of maximal members

**Proposition 4** (`card_maxM_le`; not used above). *If `𝒜 ∩ 𝒵 = ∅`, then `|𝒵| ≤ 2k`.*

If `W = ∅`, then `|𝒵| ≤ k`, as in Lemma 5. Let `W ≠ ∅` and take any `i₀ ∈ W`. Let `T` be the set of single `i` with `Y_i + i ∈ 𝒵`, and `R ⊆ T` the clique of Lemma 1, so `|T| ≤ |R| + e + f`. At most `f` maximal members contain `W`.
A maximal member that misses a point of `W` is one of the `|T|` members `Y_i + i`, or an extra root, or a top in a direction that is not single. The extra roots among them and the `|R|` roots of Lemma 2 are together at most `e`.
The tops are at most `g` in direction `i₀`, and at most `Σ 2(t_i − 1) = 2x` in the others. In total `|𝒵| ≤ f + |T| + (e − |R|) + g + 2x ≤ 2e + 2f + g + 2x ≤ 2k`. ∎

## 11. What is open

- The conjecture `|F| ≥ 2n − c`. For `n ≤ 7` a SAT solver finds minimum exactly `2n` (`notes/diamond-saturation.md`; no proof checked).
- In all our examples `|𝒵| ≤ k`. In the case `ℳ ∩ ℋ ≠ ∅` we have `|𝒜| + |𝒵| ≥ n + 2`, so a proof would give `3n/2` there.
- In all our examples `|F| ≥ n + w + w' + 3`. With `2|F| ≥ 3n + 2 − w − w'` (`three_mul_le`) this would give another proof of `4n/3`.
- A place where something may be lost (an impression, not a result): `w ≤ |𝒢| + k` and its dual each use all of `k`, although the extra members counted for `F` and for the dual can be the same.

## References

1. M.-R. Ivan, S. Jaffe, *The Exact Saturation Number for the Diamond*, arXiv:2604.06521 (2026).
2. L. Eriksson, *Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids*, Zenodo, doi:10.5281/zenodo.24658509 (2026), not refereed.
