import GenSort.LowerBound.Complete
import GenSort.LowerBound.Bound

/-!
# The lower bounds for mixtures of trees

A randomized algorithm that halts on every run, with no bound on the length of its runs, is a
probability distribution `μ : PMF (Alg V α)` over finite trees (`GenSort/Core/Mix.lean`).  The
lower bounds of Section 10 hold for these as well:

* `lemma_10_1_mix : Lemma_10_1_mix`
* `theorem_1_2_mix : Theorem_1_2_mix`
* `corollary_1_3_lower_mix : Corollary_1_3_lower_mix`

The proof is the paper's averaging over the random bits.  Every tree `t` in the support of `μ` is
correct on the finite set `S` of orders, so `∑ π ∈ S, t.cost (ord π) ≥ |S| log₂ |S|`
(`Alg.card_mul_logb_le_sum_cost`).  Taking the expectation over `t` (a finite sum exchanged with
a `tsum` in `ℝ≥0∞`) gives `∑ π ∈ S, mixCost μ (ord π) ≥ |S| log₂ |S|`, and the maximum over `S`
is at least the average.  The cost of a mixture may be infinite, so it lives in `ℝ≥0∞`.
-/

namespace GenSort

variable {V α ι : Type}

/-- The total cost of a mixture over a finite set of answer functions is the expectation of the
total cost of its trees. -/
theorem sum_mixCost (μ : PMF (Alg V α)) (f : ι → V → V → Bool) (S : Finset ι) :
    ∑ i ∈ S, mixCost μ (f i) = ∑' t, μ t * ENNReal.ofReal (∑ i ∈ S, t.cost (f i)) := by
  simp only [mixCost]
  rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
  refine tsum_congr fun t => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Alg.cost_nonneg (f i) t, Finset.mul_sum]

/-- **Kraft + Jensen for mixtures.**  If every tree in the support of `μ` outputs `g i` on every
run when the comparisons are answered by `f i`, for every `i` in a finite set `S` on which `g` is
injective, then the total expected cost over `S` is at least `|S| log₂ |S|`. -/
theorem ofReal_card_mul_logb_le_sum_mixCost (f : ι → V → V → Bool) (g : ι → α)
    (μ : PMF (Alg V α)) (S : Finset ι) (hinj : Set.InjOn g S)
    (h : ∀ t ∈ μ.support, ∀ i ∈ S, ∀ a ∈ t.outs (f i), a = g i) :
    ENNReal.ofReal ((S.card : ℝ) * Real.logb 2 S.card) ≤ ∑ i ∈ S, mixCost μ (f i) := by
  rw [sum_mixCost]
  calc ENNReal.ofReal ((S.card : ℝ) * Real.logb 2 S.card)
      = ∑' t, μ t * ENNReal.ofReal ((S.card : ℝ) * Real.logb 2 S.card) := by
        rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ∑' t, μ t * ENNReal.ofReal (∑ i ∈ S, t.cost (f i)) := by
        refine tsum_le_tsum fun t => ?_
        by_cases ht : t ∈ μ.support
        · gcongr
          exact Alg.card_mul_logb_le_sum_cost f g t S hinj (h t ht)
        · rw [(μ.apply_eq_zero_iff t).2 ht, zero_mul, zero_mul]

/-- The worst case over a nonempty `S` costs a mixture at least `log₂ |S|`. -/
theorem exists_ofReal_logb_card_le_mixCost (f : ι → V → V → Bool) (g : ι → α)
    (μ : PMF (Alg V α)) (S : Finset ι) (hS : S.Nonempty) (hinj : Set.InjOn g S)
    (h : ∀ t ∈ μ.support, ∀ i ∈ S, ∀ a ∈ t.outs (f i), a = g i) :
    ∃ i ∈ S, ENNReal.ofReal (Real.logb 2 S.card) ≤ mixCost μ (f i) := by
  refine ENNReal.exists_le_of_sum_le hS (f := fun _ => ENNReal.ofReal (Real.logb 2 S.card))
    (g := fun i => mixCost μ (f i)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ofReal_card_mul_logb_le_sum_mixCost f g μ S hinj h

/-- **Lemma 10.1 for every randomized algorithm.**  Every mixture of comparison trees that
always outputs `π` makes at least `log₂ h(G)` comparisons in expectation for some Hamiltonian
order `π`. -/
theorem lemma_10_1_mix : Lemma_10_1_mix := by
  intro n G μ hμ hpos
  classical
  set S := Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsHamOrder G π with hS
  have hnum : numHam G = S.card := numHam_eq_card G
  have hne : S.Nonempty := Finset.card_pos.1 (hnum ▸ hpos)
  obtain ⟨π, hπ, hle⟩ := exists_ofReal_logb_card_le_mixCost (fun π => ord π) (fun π => π) μ S hne
    (fun _ _ _ _ h => h) (fun t ht π hπ a ha => hμ t ht π (Finset.mem_filter.1 hπ).2 a ha)
  exact ⟨π, (Finset.mem_filter.1 hπ).2, by rw [hnum]; exact hle⟩

/-- **Theorem 1.2 for every randomized algorithm.** -/
theorem theorem_1_2_mix : Theorem_1_2_mix := by
  intro n m h5 hm
  obtain ⟨G, hGm, hpos, hbound⟩ := exists_graph_logb_numHam n m h5 hm
  refine ⟨G, hGm, fun μ hμ => ?_⟩
  obtain ⟨π, hπ, hcost⟩ := lemma_10_1_mix n G μ hμ hpos
  exact ⟨π, hπ, (ENNReal.ofReal_le_ofReal hbound).trans hcost⟩

/-- **The lower half of Corollary 1.3 for every randomized algorithm.** -/
theorem corollary_1_3_lower_mix : Corollary_1_3_lower_mix := by
  intro n hn μ hμ
  have hpos : 0 < numHam (⊤ : SimpleGraph (Fin n)) := by
    rw [numHam_top]; exact n.factorial_pos
  obtain ⟨π, -, hπ⟩ := lemma_10_1_mix n ⊤ μ hμ hpos
  refine ⟨π, le_trans (ENNReal.ofReal_le_ofReal ?_) hπ⟩
  rw [numHam_top]
  exact mul_logb_div_exp_le_logb_factorial n hn

end GenSort
