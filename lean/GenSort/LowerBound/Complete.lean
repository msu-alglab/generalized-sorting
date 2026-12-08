import GenSort.LowerBound.Kraft

/-!
# The lower bound for the complete graph (Corollary 1.3, second part)

Every order is Hamiltonian in the complete graph, so `h(K_n) = n!`, and
`log₂ n! ≥ n log₂ (n / e)` because `n^n / n! ≤ e^n` (one term of the exponential series).
-/

namespace GenSort

open Nat

/-- Hamiltonian orders stay Hamiltonian when edges are added. -/
theorem IsHamOrder.mono {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G ≤ H)
    {π : Equiv.Perm (Fin n)} (h : IsHamOrder G π) : IsHamOrder H π :=
  fun x y hxy => hGH (h x y hxy)

/-- Every order is Hamiltonian in the complete graph. -/
theorem isHamOrder_top {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsHamOrder (⊤ : SimpleGraph (Fin n)) π := by
  intro x y hxy
  rw [SimpleGraph.top_adj]
  rintro rfl
  omega

/-- `h(K_n) = n!`. -/
theorem numHam_top (n : ℕ) : numHam (⊤ : SimpleGraph (Fin n)) = n ! := by
  classical
  rw [numHam_eq_card, Finset.filter_true_of_mem fun π _ => isHamOrder_top π, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- `(n / e)^n ≤ n!`. -/
theorem div_exp_pow_le_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast n.factorial_pos
  have he : (0 : ℝ) < Real.exp 1 ^ n := by positivity
  rw [div_le_iff₀ hf] at h
  have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h
  rw [div_pow, div_le_iff₀ he]
  linarith [mul_comm (Real.exp 1 ^ n) (n ! : ℝ)]

/-- `n log₂ (n / e) ≤ log₂ n!`. -/
theorem mul_logb_div_exp_le_logb_factorial (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 (n / Real.exp 1) ≤ Real.logb 2 (n ! : ℝ) := by
  rw [← Real.logb_pow]
  refine Real.logb_le_logb_of_le (by norm_num) ?_ (div_exp_pow_le_factorial n)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- **Corollary 1.3, lower bound.**  On the complete graph every algorithm that always outputs
`π` makes at least `n log₂ (n / e)` comparisons in expectation for some order `π`. -/
theorem corollary_1_3_lower :
    ∀ n : ℕ, 1 ≤ n → ∀ t : Alg (Fin n) (Equiv.Perm (Fin n)), Sorts (⊤ : SimpleGraph (Fin n)) t →
      ∃ π : Equiv.Perm (Fin n), (n : ℝ) * Real.logb 2 (n / Real.exp 1) ≤ t.cost (ord π) := by
  intro n hn t ht
  have hpos : 0 < numHam (⊤ : SimpleGraph (Fin n)) := by
    rw [numHam_top]; exact n.factorial_pos
  obtain ⟨π, -, hπ⟩ := lemma_10_1 n ⊤ t ht hpos
  refine ⟨π, le_trans ?_ hπ⟩
  rw [numHam_top]
  exact mul_logb_div_exp_le_logb_factorial n hn

end GenSort
