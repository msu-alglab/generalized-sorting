import GenSort.LowerBound.Kraft
import GenSort.LowerBound.Complete
import GenSort.LowerBound.Chain
import GenSort.LowerBound.Numeric
import GenSort.LowerBound.Bound
import GenSort.LowerBound.Mix

/-!
# The lower bound (Section 10 of the paper)

For randomized comparison trees `Alg`:

* `GenSort.lemma_10_1 : Lemma_10_1`                      (in `LowerBound/Kraft.lean`)
* `GenSort.corollary_1_3_lower`                          (in `LowerBound/Complete.lean`)
* `GenSort.theorem_1_2 : Theorem_1_2`                    (here)

For mixtures of trees `PMF (Alg V α)`, that is, for every randomized comparison algorithm that
halts on every run (all in `LowerBound/Mix.lean`):

* `GenSort.lemma_10_1_mix : Lemma_10_1_mix`
* `GenSort.theorem_1_2_mix : Theorem_1_2_mix`
* `GenSort.corollary_1_3_lower_mix : Corollary_1_3_lower_mix`

Theorem 1.2 is Lemma 10.1 applied to the graph of `exists_graph_logb_numHam`
(`LowerBound/Bound.lean`): the chain of cliques with blocks of `b = ⌊2m / (3n)⌋` vertices, with
further edges added to reach exactly `m` edges.
-/

namespace GenSort

/-- **Theorem 1.2.**  For all `n` and `m` with `5n ≤ m ≤ C(n, 2)` there is a graph with `n`
vertices and `m` edges on which every randomized algorithm that always outputs `π` makes at
least `(1/6) n log₂(2 + m/n)` comparisons in expectation for some order `π`. -/
theorem theorem_1_2 : Theorem_1_2 := by
  intro n m h5 hm
  obtain ⟨G, hGm, hpos, hbound⟩ := exists_graph_logb_numHam n m h5 hm
  refine ⟨G, hGm, fun t ht => ?_⟩
  obtain ⟨π, hπ, hcost⟩ := lemma_10_1 n G t ht hpos
  exact ⟨π, hπ, hbound.trans hcost⟩

end GenSort
