# Diamond-saturated families without the empty set and the full set have at least 3n/2 − 1 members

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-25/26.
> The theorem is checked by Lean (`ErdosResearch/DiamondInteriorCut.lean`, theorem `three_mul_le_two_mul_add_two`, no `sorry`, standard axioms;
> output in `notes/data/diamond-lean-check.txt`).
> The text below is the same proof in prose. The names in `code` are the Lean lemmas.
> Earlier versions proved `4n/3` and `(7n − 4)/5` with longer arguments. They are in the git history (sessions 262 and 263), with their Lean files.

## 1. Result

A family `F` of subsets of `[n]` is *diamond-saturated* if it contains no four members `a ⊂ b, c ⊂ d` with `b`, `c` incomparable (an induced diamond),
but adding any other subset of `[n]` creates such a diamond.

Ivan and Jaffe [1] proved that `|F| ≥ n + 1`, and that this is best possible. All families of that size contain `∅` or `[n]`.
They conjecture that a family with neither of them (we call it *interior*) has at least `2n − c` members, for a constant `c`.
Eriksson [2] claims the bound `n + 2` for `n ≥ 3` and lists the rest as open.

**Theorem** (`three_mul_le_two_mul_add_two`). Every interior diamond-saturated family of subsets of `[n]` has at least `3n/2 − 1` members.

We know no earlier bound of the form `(1 + ε)n`. The value `2n` is reached for every `n ≥ 3`, so the constant `3/2` is probably not the truth.

## 2. Notation and what is used

`F` is an interior saturated family with `|F| = n + k`. `p + i` and `p − i` add and remove one point.
The complements of the members form an interior saturated family too; "dual" means the same statement for it.

- `𝒜` and `𝒵` are the families of minimal and of maximal members. If some member is in both, `|F| ≥ 2n + 1` (`two_mul_add_one_le_of_isolated`), so from now on `𝒜 ∩ 𝒵 = ∅`.
- `W` is the set of points in no minimal member and `W'` the set of points in all maximal members; `w = |W|` and `w' = |W'|`.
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
- **(M)** For `q ∈ ℋ` there are different maximal members `z_y`, one for each `y ∈ q`, with `y ∉ z_y ⊇ q − y` (`exists_miss`). Reason: `q` lies strictly inside a minimal top `Y`, and for each `y ∈ Y` some maximal member contains `Y − y` and not `y`.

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

## 6. There are few twins

A point is *missed twice* above a member `f` if two incomparable members contain `f` and do not contain the point (`Twice`).

**Lemma 5** (the tree lemma with a gain, `card_add_card_le_mass`). *In the situation of Lemma 1, let `U ⊆ V ∩ W'` be a set of points that are missed twice above `f`.
Then at least `|V| + |U|` members contain `f`, do not contain `W`, and are not maximal.*

By induction from above, as in Lemma 2. Let `u ∈ U`, and let `a`, `b` be the members next above `f` towards two incomparable members that miss `u`. If `a ≠ b`, count `u` above `a` and above `b`.
If `a = b`, then `u` is missed twice above `a`, and by induction it counts twice there. The points of `V \ U` are counted as in Lemma 2.
The points that are counted above one next member lie with it in a maximal member: for those given by `ψ` this is Lemma 1, and the points of `U` lie in all maximal members. ∎

**(B)** *If `g` is a member and `V ⊆ g ∩ W ∩ W'`, at least `|V| − 1` members lie strictly inside `g`, meet `V`, and are outside `𝒜 ∪ ℳ ∪ 𝒵`* (`exists_below`).
Let `P` be a smallest set among `g` and the members of `ℳ` inside `g`. It contains `V`. Lemma 2 for the dual, at `P`, gives `|V|` members inside `P` that meet `V` and are not minimal.
One of them may be `P`, and the others are not in `ℳ` by the choice of `P`.

**Lemma 6** (`exists_below_of_not_twice`). *Let `x₀ ⊇ A` be a member and `z ∈ 𝒵` with `x₀ ⊄ z`. Let `V ⊆ W ∩ W'` be disjoint from `x₀`, and suppose that no point of `V` is missed twice above `A`.
Then at least `|V| − 1` members lie in `z`, do not contain `A`, and are outside `𝒜 ∪ ℳ ∪ 𝒵`.*

If `A ⊄ z`, use (B) with `g = z`. Let `A ⊆ z`. Let `f₀` be the largest member with `A ⊆ f₀ ⊆ x₀ ∩ z`, and `g` the member next above `f₀` towards `z`.
Then `g ⊄ x₀` by the choice of `f₀`, and `x₀ ⊄ g` because `x₀ ⊄ z`. So `g` and `x₀` are incomparable members above `A`. Since `x₀` misses all of `V`, the hypothesis gives `V ⊆ g`. Use (B) with `g`.
A member `p` that it gives does not contain `A`: otherwise `p ⊂ g` gives `p ⊆ f₀ ⊆ x₀`, and then `p` does not meet `V`. ∎

**Proposition 6** (`card_twin_le_cut`). *`t ≤ k − |𝒵| + 2`.*

There are `A₀ ∈ 𝒜` and `Z₀ ∈ 𝒵` with `A₀ ⊄ Z₀` (`exists_inA_not_subset`). To see this, let `A₀` be a minimal member inside some `q ∈ ℋ`, and `a ∈ A₀`. Since `q` misses `W'`, some maximal member `Z₀` misses `a`.

For each twin `x` choose a point `π(x) ∈ c \ x`, where `c` is the next member in `T`. By Lemma 4 all members strictly above `x` contain `π(x)`. So different twins have different points. Let `J` be the set of these points; `J ⊆ W ∩ W'`. Split the twins into three classes.

1. *`π(x)` is missed twice above `A`.* Let there be `t₀` such twins. By Lemma 5 with `f = A` and `V = W`, at least `w + t₀` members contain `A`, do not contain `W` and are not maximal.
2. *`π(x)` is not missed twice above `A`, and `x ⊆ Z₀`.* Let there be `t₁` such twins, and let `J₁` be the set of their points. Lemma 2 at `A₀` with `V = J₁` gives `t₁` members `p ⊇ A₀` that are not maximal and miss some `π(x) ∈ J₁`.
   All but `A₀` are outside `𝒜 ∪ ℳ ∪ 𝒵`. *Such a `p` does not contain `A`.* Otherwise `p` and `x` are comparable, because both contain `A` and miss `π(x)`. But `p ⊆ x` gives `A₀ ⊆ x ⊆ Z₀`, and `x ⊂ p` gives `π(x) ∈ p`.
3. *`π(x)` is not missed twice above `A`, and `x ⊄ Z₀`.* Let there be `t₂ ≥ 1` such twins (if there are none, nothing is needed), `x₀` the smallest one, and `J₂` the set of their points. Then `J₂ ∩ x₀ = ∅`. Lemma 6 with `z = Z₀` and `V = J₂` gives `t₂ − 1` members inside `Z₀`.

A member from 2 contains `A₀` and a member from 3 lies in `Z₀`, so no member is in both lists. Now (1) with `e = t₀` and `N = (t₁ − 1) + (t₂ − 1)` gives `n + |𝒵| + t − 2 ≤ |F|`. ∎

## 7. Proof of the theorem

By Propositions 2, 3 and 4 we may suppose that we are in the case of Section 5 (in the others `2|F| ≥ 3n − 1`). There

`n ≤ k + |𝒵| + t`  and  `t ≤ k − |𝒵| + 2`.

The sum is `n ≤ 2k + 2`. With `k = |F| − n` this is `3n ≤ 2|F| + 2`. ∎

## 8. What is open

- The conjecture `|F| ≥ 2n − c`. For `n ≤ 7` a SAT solver finds minimum exactly `2n` (`notes/diamond-saturation.md`; no proof checked).
- Where the proof loses: the members of `ℋ` above `A` are already counted in `𝒵 ∪ ℋ`, and Proposition 5 replaces them by the maximal members. If about `n/2` members of `ℋ` contain `A`, this costs `n/2`.
- Two ways to avoid that loss are closed. The bound would follow from `|𝒵 ∪ {q ∈ ℋ : A ⊄ q}| ≥ n − w' − c` and from Lemma 2 for *every* minimal member with `V = W`. Both are false: `interior_data.py refuted` checks families where they fail by more and more.
- One inequality that would recover part of it: `|F| + |𝒵| ≥ 2n + |ℋ \ 𝒵|`. No failure in our data (`interior_data.py`, test `weight`), and no proof.

## References

1. M.-R. Ivan, S. Jaffe, *The Exact Saturation Number for the Diamond*, arXiv:2604.06521 (2026).
2. L. Eriksson, *Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids*, Zenodo, doi:10.5281/zenodo.24658509 (2026), not refereed.
