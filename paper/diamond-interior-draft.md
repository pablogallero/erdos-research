# Diamond-saturated families without the empty set and the full set have at least (7n − 4)/5 members

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-25.
> The theorem is checked by Lean (`ErdosResearch/DiamondInteriorTwin.lean`, theorem `seven_mul_le`, no `sorry`, standard axioms;
> output in `notes/data/diamond-lean-check.txt`).
> The text below is the same proof in prose. The names in `code` are the Lean lemmas.
> An earlier version of this draft proved `4n/3` in another, longer way. It is in the git history (session 262), and in Lean as `four_mul_le`.

## 1. Result

A family `F` of subsets of `[n]` is *diamond-saturated* if it contains no four members `a ⊂ b, c ⊂ d` with `b`, `c` incomparable (an induced diamond),
but adding any other subset of `[n]` creates such a diamond.

Ivan and Jaffe [1] proved that `|F| ≥ n + 1`, and that this is best possible. All families of that size contain `∅` or `[n]`.
They conjecture that a family with neither of them (we call it *interior*) has at least `2n − c` members, for a constant `c`.
Eriksson [2] claims the bound `n + 2` for `n ≥ 3` and lists the rest as open.

**Theorem 1** (`seven_mul_le`). Every interior diamond-saturated family of subsets of `[n]` has at least `(7n − 4)/5` members.

**Theorem 2** (`three_mul_le_add_inter`). `2|F| ≥ 3n − 1 − |W ∩ W'|`, where `W` is the set of points in no minimal member and `W'` the set of points in all maximal members.

We know no earlier bound of the form `(1 + ε)n`. The value `2n` is reached for every `n ≥ 3`, so the constant `7/5` is probably not the truth.

## 2. Notation and what is used

`F` is an interior saturated family with `|F| = n + k`. `p + i` and `p − i` add and remove one point.
The complements of the members form an interior saturated family too; "dual" means the same statement for it.

- `𝒜` and `𝒵` are the families of minimal and of maximal members. If some member is in both, `|F| ≥ 2n + 1` (`two_mul_add_one_le_of_isolated`), so from now on `𝒜 ∩ 𝒵 = ∅`.
- `W` and `W'` are as in Theorem 2; `w = |W|` and `w' = |W'|`.
- A *bottom* is a set that is the lowest set of a diamond whose other three sets are in `F`. `ℳ` is the family of the middle sets of the diamonds over maximal bottoms.
  `ℋ` is the dual family: the middle sets of the diamonds under minimal tops.
- `c` is *next above* `x` if `x ⊂ c` are members with no member strictly between them (`Child`).

What is used from the first part of the work (`DiamondInterior.lean`; the first two items are variants of steps of [1]):

- **(E)** For `i ∈ W` and `A ∈ 𝒜` there is `Y ∈ F` with `A ⊆ Y`, `i ∉ Y` and `Y + i ∈ F` (`exists_edge`).
- **(C)** `|𝒜| + |ℳ| + w ≥ n + 1` (`count_all` with `hasPair`), and `|𝒜 ∪ ℳ| + max(w, 1) ≥ n + 1` (`card_lower'`).
  Every member of `ℳ` contains `W`, and is not a maximal member. Dually, every member of `ℋ` misses `W'`, and is not a minimal member.
- **(D)** If `ℳ ∩ ℋ = ∅`, then `𝒜 ∪ ℳ` and `𝒵 ∪ ℋ` are disjoint. Call a member *new* if it is in neither. If there are `N` new members, then
  `2n + 2 + N ≤ |F| + max(w, 1) + max(w', 1)` (`count_two`).
- **(U)** Let `f ∈ F`, and let `S = f ∪ V ∉ F` with `∅ ≠ V ⊆ W`. If `S` is inside a member, there are members `f ⊂ d ⊂ z` with `S ⊂ z` and `d`, `S` incomparable (`exists_incomparable_above`).
- **(M)** For `q ∈ ℋ` there are different maximal members `z_y`, one for each `y ∈ q`, with `y ∉ z_y ⊇ q − y`, and `|𝒵| ≥ |q| + 1` (`exists_miss`, `card_lt_card_maxM`). Reason: `q` lies strictly inside a minimal top `Y`, and for each `y ∈ Y` some maximal member contains `Y − y` and not `y`.

We also use all the time that two members with a common member below and a common member above are comparable, because otherwise they form a diamond (`comparable`). So the members above a member `f` form a tree.

## 3. The members above one member

**Lemma 1** (`exists_assign`). *Let `f ⊂ z` be members and `∅ ≠ V ⊆ W` with `V ⊆ z` and `V ∩ f = ∅`. Let `g ⊆ z` be next above `f`. Then all points `u ∈ V`, except at most one, can be given a member `ψ(u)` next above `f` such that `u ∉ ψ(u)`,
and such that `ψ(u)` and all the points with the same `ψ` lie together in a member. If a point is left out, then `g \ f ⊆ V`.*

The points of `V \ g` get `g`. Let `U ⊆ V ∩ g` with `f ∪ U ⊊ g`. Then `f ∪ U ∉ F`, and (U) gives a member `d` above `f` with `d ⊉ U`, inside a member that contains `f ∪ U`. Let `c` be next above `f` with `c ⊆ d`. The points of `U \ c` get `c`. Go on with `U ∩ c`.
For `U` take `V ∩ g`; if `f ∪ (V ∩ g) = g`, first leave out one point. ∎

**Lemma 2** (the tree lemma, `card_le_card_nodes`). *In the situation of Lemma 1, at least `|V|` members contain `f`, do not contain `V`, and are not maximal.*

By induction from above. The members above different `ψ(u)` are different. Above `c = ψ(u)`, induction gives one member for each point `v` with `ψ(v) = c`. The point left out, if any, is paid by `f`. ∎

**Lemma 3** (`card_le_card_nodesN`). *In the same situation, let `a` be the number of members that contain `f`, do not contain `V`, are not maximal and not in `ℋ`. Let `ℓ` be the number of maximal members that contain `f` and some member of `ℋ`. Then `|V| ≤ a + ℓ`.*

The same induction. It can only fail at `f ∈ ℋ`, because then `f` does not count. If `g` lies in a member `q ∈ ℋ`, (M) gives `|g \ f|` maximal members that contain `f` and not `g`; they pay for `V ∩ g`, and `g` for the rest.
If not, no member above `g` is in `ℋ`. So Lemma 2 can be used at `g`, and the maximal members above `g`, which contain `f`, are left over. ∎

**Proposition 1** (`add_card_maxM_le`). *`|𝒵| ≤ k`, and dually `|𝒜| ≤ k`.*

Let `A` be a minimal member inside some `P ∈ ℳ`. Lemma 2 with `f = A`, `V = W`, `z = P` gives `w` members. All but `A` are outside `𝒜 ∪ ℳ ∪ 𝒵`. So `|F| ≥ |𝒜 ∪ ℳ| + |𝒵| + (w − 1) ≥ n + |𝒵|` by (C); for `w = 0` this is clear. ∎

More generally, if `w ≥ 1`, `N` members outside `𝒜 ∪ ℳ ∪ 𝒵` do not contain `A`, and at least `w + e` members contain `A`, do not contain `W` and are not maximal, then

**(1)** `n + |𝒵| + N + e ≤ |F|`  (`add_card_maxM_add_le'`).

**Proposition 2** (`three_mul_add_two_le_of_inM_inM`). *If `ℳ ∩ ℋ ≠ ∅`, then `2|F| ≥ 3n + 2`.* Let `P` be a common member, `B ⊂ P` a maximal bottom and `Y ⊃ P` a minimal top. As in (M), `|𝒵| ≥ |Y|` and `|𝒜| ≥ n − |B|`. So `2k ≥ |𝒜| + |𝒵| ≥ n + 2`. ∎

**Proposition 3** (`three_mul_add_one_le`). *`2|F| ≥ 3n + 1 − min(w, w')`.* By the previous results we may suppose `𝒜 ∩ 𝒵 = ∅` and `ℳ ∩ ℋ = ∅`. Lemma 3 with `f = A`, `V = W` gives at least `w − 1 − ℓ` new members.
By Proposition 1, `ℓ ≤ |𝒵| ≤ k`. If `w, w' ≥ 1`, (D) gives `2n + 2 + (w − 1 − k) ≤ n + k + w + w'`, that is, `3n + 1 ≤ 2|F| + w'`.
If `w' = 0`, some maximal member does not contain `A` (`card_leaves_lt`), so `ℓ ≤ k − 1`, which makes up for the `max(w', 1)` in (D). The case `w = 0` is similar, and the dual gives the minimum. ∎

From now on `ℳ ∩ ℋ = ∅` and `w, w' ≥ 1` (if one of them is `0`, Proposition 3 gives `2|F| ≥ 3n + 1`).

## 4. The full case

`F` is *full* if every maximal member that contains a member of `ℋ` contains `W`.

**Proposition 4** (`three_mul_le_of_full`). *If `F` and the dual are full, then `2|F| ≥ 3n − 1`.*

Over a maximal bottom there are two members of `ℳ` inside one member, and no member is inside both. Let `T` be a maximal member that contains them. In the dual way there are two members of `ℋ`, not both inside `T`, that contain a common minimal member `A`.
So there is `f ∈ ℋ` with `A ⊆ f ⊄ T`, and we can take it maximal in `ℋ`. In the same way there is `P ∈ ℳ`, minimal in `ℳ`, with `A ⊄ P ⊆ T`. Four sets of new members:

- `a₁`: above `f`. Lemma 2 at `f` with `V = W \ f` gives at least `w − |W ∩ f| − 1` of them. (A maximal member above `f` contains `W`, and no other member of `ℋ` lies above `f`.)
- `a₂`: above `A`, not containing `W ∩ f`. Lemma 3 with `V = W ∩ f` gives at least `|W ∩ f| − 1 − ℓ`. For `y ∈ W ∩ f` the maximal member `z_y` of (M) does not contain `W`, so by hypothesis it contains no member of `ℋ`. So `ℓ ≤ |𝒵| − |W ∩ f|`.
- `b₁`, `b₂`: the same for the dual, with `P` for `f` and `T` for `A`. The members of `b₁` lie in `P`, those of `b₂` in `T`.

`a₁` and `a₂` are disjoint, and so are `b₁` and `b₂`. A member of `a₁` or `a₂` contains `A`, so it is not inside `P`. A member of `a₁` contains `f`, so it is not inside `T`. So `a₁, a₂, b₁` are disjoint, and `a₁, b₁, b₂` too.
Use (D) for both triples and add. The terms with `|W ∩ f|` and its dual cancel, and `4n − 2 ≤ 2|F| + |𝒜| + |𝒵| ≤ 2|F| + 2k`. ∎

## 5. The other case: twins

Suppose `F` is not full (if it is the dual that is not full, exchange the two). So some `T ∈ 𝒵` contains a member of `ℋ` and does not contain `W`. Let `A` be a minimal member inside some member of `ℳ`.

**Lemma 4** (`Child.subset_of_ssubset`, `Child.subset_of_ssubset'`). *Let `c` be next above `x`. If `c \ x ⊆ W'`, all members strictly above `x` contain `c`. If `c \ x ⊆ W`, all members strictly below `c` lie in `x`.*

The two are dual. For the first, let `p ⊃ x`, and let `z ⊇ p` be maximal. Then `c ⊆ x ∪ W' ⊆ z`, so `c` and `p` are comparable, and `p ⊂ c` is impossible. ∎

A *twin* is a member `x ⊇ A` with a next member `c ⊆ T` such that `c \ x ⊆ W ∩ W'`. The twins form a chain. Let `t` be their number.

**Proposition 5** (`exists_twins`). *`2n ≤ |F| + |𝒵| + t`.*

Say that `x` is a *step* if `A ⊆ x ⊂ T`, `x` meets `W'`, and the next member `c ⊆ T` above `x` has `c \ x ⊆ W`. If moreover `c \ x ⊄ W'`, call `c` *excused*. Let

- `𝒮₁` be the members that contain `A`, do not contain `W`, are not maximal, not in `ℋ`, and miss `W'` if they lie in `T`;
- `𝒮₂` be the members inside `T` that meet `W'` and are not minimal, and `𝒮₂'` those of them that are not excused.

*(a) `w ≤ |𝒮₁| + |𝒵| + s`, where `s` is the number of steps* (`card_le_mass_up`). For a member `f ⊇ A` and `V` as in Lemma 1, let `c(f)` be the number of members above `f` in `𝒮₁`, plus the number of maximal members above `f`, plus the number of steps above `f` (all including `f`).
We show by induction from above that `c(f) ≥ |V|`, and `c(f) ≥ |V| + 1` if no member of `ℋ` contains `f`. If `V = ∅`, a maximal member is enough. Let `V ≠ ∅`, and use Lemma 1.

- *No member of `ℋ` contains `f`.* Then each next member gives one more than its points. If `f` counts, this is enough. If not, `f` lies in `T`, meets `W'` and is not a step. Let `c` be the next member towards `T`. If `c ≠ g`, there are two next members, so the gain is two. If `c = g`, then `g \ f ⊄ W`, so no point was left out.
- *Some member of `ℋ` contains `f`.* Then `f` misses `W'`, so `f` counts unless `f ∈ ℋ`. If `f ∈ ℋ`, argue as in Lemma 3.

*(b) `w' ≤ |𝒮₂'|`* (`card_le_mass_low`). This is Lemma 2 for the dual, at `T`. It has to be seen that an excused `c` is not needed. By Lemma 4 the only next member below `c` is `x`. By Lemma 1, `c` itself is needed only if `c \ x ⊆ W'`, which is false.

*(c)* `𝒮₁` and `𝒮₂` are disjoint, and all their members are new, except `A` and `T`. By (D), `2n + |𝒮₁| + |𝒮₂| ≤ |F| + w + w'`. A step that is not a twin gives an excused member, and by Lemma 4 different steps give different ones. So `|𝒮₂| ≥ |𝒮₂'| + s − t`. With (a) and (b) the claim follows. ∎

With `|𝒵| ≤ k` and `t ≤ |W ∩ W'|` (each twin has its own point of `c \ x`), Proposition 5 gives `3n ≤ 2|F| + |W ∩ W'|`. This proves Theorem 2.

## 6. There are not too many twins

**Lemma 5** (`Trunk.not_three`). *At most two members contain all minimal members and lie in all maximal members.*

Such members are comparable to every member. The members between two of them are of the same kind, so if there are three, there are three consecutive ones `t₁ ⊂ t₂ ⊂ t₃`.
A set strictly between two consecutive ones would be comparable to all members of `F`. Added to `F`, it could not be a middle set of a diamond; and if it were the lowest or the highest set, the larger or the smaller of the two could take its place. So there is no such set: `t₂ = t₁ + i` and `t₃ = t₂ + j`.
A member without `i` lies in `t₁`, and one without `j` lies in `t₂`. Let `S = [n] − i − j`. If a member contained `S`, it would be `[n]`, or it would lie in `t₂`, and then `t₃ = [n]`. So `S` lies in no member, and it is the top of a diamond `a ⊂ x, y`. Now `x` and `y` miss `i`, so `a, x, y, t₁` is a diamond in `F`. ∎

**Lemma 6** (`add_card_inter_le`). *`|W ∩ W'| ≤ k + 1`.*

A member `p` is a *top in direction* `i ∈ W` if `i ∈ p` and `p − i ∈ F`. This happens for at most one `i`: if also `p − j ∈ F`, a minimal member `A ⊆ p` gives the diamond `A, p − i, p − j, p`. By (E) there is a top in each direction.

*At most one point of `W ∩ W'` has only one top.* If `i` has only one, let it be `Y + i`. By (E) and its dual, `Y` contains all minimal members and `Y + i` lies in all maximal members. So `Y` and `Y + i` are as in Lemma 5. Two such points would give three members of that kind.

*At most `k` points of `W − i₀` have two tops or more, for any `i₀ ∈ W`.* From `P ∈ ℳ` go down inside `F`, removing points of `W` one at a time, until this is not possible or a top in direction `i₀` is reached. Call the result `X(P)`. It contains `i₀`, so it is not minimal. It is not a top in another direction.
Since `X(P) ∪ W = P`, different `P` give different `X(P)`. If `m` points of `W − i₀` have two tops or more, then `|F| ≥ |𝒜| + |ℳ| + (w − 1 + m) ≥ n + m` by (C). ∎

**Proposition 6** (`card_twin_le`). *`t ≤ 2(k − |𝒵|) + 3`.*

Each twin `x` has a point `π(x) ∈ c \ x`. By Lemma 4 different twins have different points, and a larger twin contains the points of the smaller ones.

*The twins that do not lie in all maximal members are at most `k − |𝒵| + 1`* (`card_add_le_of_not_subset`). Let `x₀` be the smallest, `z ⊉ x₀` a maximal member, and `J` the set of the points `π(x)` of these twins. Then `J ⊆ W ∩ W'`, `J ∩ x₀ = ∅` and `J ⊆ z`. We use:

**(B)** *If `g` is a member and `V ⊆ g ∩ W ∩ W'`, at least `|V| − 1` members lie strictly inside `g`, meet `V`, and are outside `𝒜 ∪ ℳ ∪ 𝒵`* (`exists_below`). Let `P` be a smallest set among `g` and the members of `ℳ` inside `g`. It contains `V`. Lemma 2 for the dual, at `P`, gives `|V|` members inside `P` that meet `V` and are not minimal. One of them may be `P`, and the others are not in `ℳ` by the choice of `P`.

- If `A ⊄ z`, use (B) with `g = z` and `V = J`, and then (1).
- If `A ⊆ z`, let `f₀` be the largest member with `A ⊆ f₀ ⊆ z ∩ x₀`. Let `g` and `g'` be next above `f₀`, towards `x₀` and towards `z`. They are different. *The points of `J \ g'` are paid twice in the tree above `A`*: they are neither in `g` nor in `g'`, and they lie in all maximal members.
  So in the induction of Lemma 2 at `f₀` they can be added to the points of both `g` and `g'`. Hence at least `w + |J \ g'|` members contain `A`, do not contain `W` and are not maximal (`card_add_le_mass_node_of_subset`).
  For `J ∩ g'` use (B) with `g'`. The members it gives do not contain `A`: otherwise they would lie in `f₀ ⊆ x₀`, which misses `J`. Now use (1).

*The twins that lie in all maximal members and do not contain all minimal members are at most `k − |𝒵| + 1`* (`card_add_le_of_not_subset'`). Let `x₀` be the largest, `A' ⊄ x₀` a minimal member, and `J` the set of their points. Lemma 2 at `A'` with `V = J` gives `|J|` members `p ⊇ A'` that are not maximal and miss some `π(x) ∈ J`.
Such a `p` does not contain `A`: otherwise `p` and `x₀` are comparable, because a maximal member above `p` contains `x₀`. If `p ⊆ x₀`, then `A' ⊆ x₀`. If `x ⊆ x₀ ⊆ p`, then `x ≠ p`, so `p` contains `π(x)` by Lemma 4. Now use (1).

*At most one twin contains all minimal members and lies in all maximal members.* If `x ⊂ x'` are two, then `x`, `x'` and the member next to `x'` contradict Lemma 5. ∎

## 7. Proof of Theorem 1

By Propositions 2, 3 and 4 we may suppose that we are in the case of Section 5 (in the others `2|F| ≥ 3n − 1`, which is more than enough). There

`n ≤ k + |𝒵| + t`,  `t ≤ 2(k − |𝒵|) + 3`,  `t ≤ |W ∩ W'| ≤ k + 1`.

Twice the first, plus the other two: `2n ≤ 5k + 4`. With `k = |F| − n` this is `7n ≤ 5|F| + 4`. ∎

## 8. What is open

- The conjecture `|F| ≥ 2n − c`. For `n ≤ 7` a SAT solver finds minimum exactly `2n` (`notes/diamond-saturation.md`; no proof checked).
- `3n/2`. It would follow from `t ≤ k − |𝒵| + c`. The two kinds of twins in Proposition 6 are counted apart, each with all of `k − |𝒵|`. The members found for one kind and for the other may be the same, and we do not know how to separate them.
  In the examples of the case `ℳ ∩ ℋ = ∅` that we have, `|W ∩ W'| ≤ 1`.
- In all our examples `|F| ≥ n + w + w' + 3`.

## References

1. M.-R. Ivan, S. Jaffe, *The Exact Saturation Number for the Diamond*, arXiv:2604.06521 (2026).
2. L. Eriksson, *Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids*, Zenodo, doi:10.5281/zenodo.24658509 (2026), not refereed.
