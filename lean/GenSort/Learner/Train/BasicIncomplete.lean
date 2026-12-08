import GenSort.Learner.Train.Basic
import GenSort.Tools.Chernoff

/-!
# Training of one class: the probability of an incomplete class (field `incomplete`)

The number of records of the batch is a sum of `m` independent indicators with mean
`μ = m |B| / f`.  If `μ ≥ 2N + 31`, fewer than `N` records means at most `μ/2` records, which has
probability at most `e^{-μ/8} ≤ e^{-31/8} < 1/36` by Fact 2.1.
-/

namespace GenSort

variable {n : ℕ}

/-- `e^{-31/8} ≤ 1/36`. -/
theorem exp_neg_31_8_le : Real.exp (-(31 / 8)) ≤ 1 / 36 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.exp (31 / 8 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (7 / 8) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have h2 : (15 / 8 : ℝ) ≤ Real.exp (7 / 8) := by
    linarith [Real.add_one_le_exp (7 / 8 : ℝ)]
  have h3 : (36 : ℝ) ≤ Real.exp (31 / 8) := by
    rw [h1]
    have hb : (2.7 : ℝ) * 2.7 * 2.7 * (15 / 8)
        ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (7 / 8) := by
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
      exact mul_le_mul (mul_le_mul (mul_le_mul h27 h27 (by norm_num) (by positivity)) h27
        (by norm_num) (by positivity)) h2 (by norm_num) (by positivity)
    norm_num at hb ⊢
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h3

/-- The number of records as the number of batch positions holding a positive cell. -/
theorem ncard_records {Ω : Type} [DecidableEq Ω] {m : ℕ} (c : Fin m → Ω) (B : Finset Ω) :
    {i | c i ∈ B}.ncard = (recs c B).length := by
  rw [length_recs_eq_card, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- A uniform cell of the table is positive with probability `|B|/f`. -/
theorem uniformOn_P_mem_B (T : Table n) (o : Fin n → Fin n → Bool) (hF : T.F.Nonempty) :
    (Dist.uniformOn T.F hF).P (fun c => c ∈ T.B o) = (T.B o).card / T.F.card := by
  rw [Dist.uniformOn_P]
  congr 2
  rw [Finset.filter_mem_eq_inter]
  rw [Finset.inter_eq_right.mpr (T.B_subset o)]

/-- Chernoff for the number of records of the batch. -/
theorem batch_few_records (T : Table n) (o : Fin n → Fin n → Bool) (hF : T.F.Nonempty) (m : ℕ) :
    (batchDist T hF m).P (fun batch =>
        ((recs batch (T.B o)).length : ℝ) ≤ (m * (T.B o).card / T.F.card : ℝ) / 2)
      ≤ Real.exp (-(m * (T.B o).card / T.F.card : ℝ) / 8) := by
  have h := chernoff_lower (fun _ : Fin m => Dist.uniformOn T.F hF) (fun _ c => c ∈ T.B o)
  have hμ : (∑ _i : Fin m, (Dist.uniformOn T.F hF).P (fun c => c ∈ T.B o))
      = m * (T.B o).card / T.F.card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, uniformOn_P_mem_B]
    ring
  rw [hμ] at h
  simp only [ncard_records] at h
  exact h

/-- **Field `incomplete` of `TrainSpec`.** -/
theorem train_incomplete : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)), T.F.Nonempty →
    (2 * NOf n T.D + 31 : ℝ) ≤ m * (T.B (ord π)).card / T.F.card →
    (train T m).E (ord π) (fun out => if out.complete then 0 else 1) ≤ 1 / 36 := by
  intro T m π hF hμ
  classical
  rw [train_E T m (ord π) hF]
  have hin : ∀ (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D)
      (batch : Fin m → Cell n),
      (if (trainFn T m (ord π) pilots refs batch).complete = true then (0 : ℝ) else 1)
        = if NOf n T.D ≤ (recs batch (T.B (ord π))).length then 0 else 1 := by
    intro pilots refs batch
    simp only [trainFn_complete]
  simp only [hin, Dist.E_const]
  have hN : (0 : ℝ) ≤ NOf n T.D := Nat.cast_nonneg _
  calc (batchDist T hF m).E (fun batch =>
          if NOf n T.D ≤ (recs batch (T.B (ord π))).length then (0 : ℝ) else 1)
      ≤ (batchDist T hF m).P (fun batch => ((recs batch (T.B (ord π))).length : ℝ)
          ≤ (m * (T.B (ord π)).card / T.F.card : ℝ) / 2) := by
        rw [Dist.P_eq_E_ite]
        refine Dist.E_mono' _ fun batch => ?_
        by_cases h : NOf n T.D ≤ (recs batch (T.B (ord π))).length
        · rw [ite_eq_left h]
          split_ifs <;> norm_num
        · rw [ite_eq_right h]
          have h1 : (recs batch (T.B (ord π))).length + 1 ≤ NOf n T.D := by omega
          have h2 : ((recs batch (T.B (ord π))).length : ℝ) + 1 ≤ NOf n T.D := by
            exact_mod_cast h1
          rw [ite_eq_left (by linarith)]
    _ ≤ Real.exp (-(m * (T.B (ord π)).card / T.F.card : ℝ) / 8) :=
        batch_few_records T (ord π) hF m
    _ ≤ Real.exp (-(31 / 8)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 36 := exp_neg_31_8_le

end GenSort
