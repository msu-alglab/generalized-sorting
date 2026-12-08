import GenSort.Core.Dist

/-!
# Fact 2.1 (Chernoff) and elementary counting bounds
-/

namespace GenSort

open Finset

/-! ### Helpers for the Chernoff bound -/

/-- `(1/2)^n = e^{-n ln 2}`. -/
theorem half_pow_eq_exp (n : ℕ) : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
  rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The number of successes as an exponent: `∏_i (1/2)^{[S_i]} = (1/2)^X`. -/
theorem prod_half_eq_pow_ncard {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ ({i | p i}.ncard) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- `E 2^{-[S]} = 1 - P(S)/2`. -/
theorem Dist.E_half_indicator {Ω : Type} [Fintype Ω] (d : Dist Ω) (S : Ω → Prop)
    [DecidablePred S] :
    d.E (fun x => if S x then (1 / 2 : ℝ) else 1) = 1 - d.P S / 2 := by
  classical
  have h : d.E (fun x => if S x then (1 / 2 : ℝ) else 1)
      = d.E (fun x => 1 - (1 / 2 : ℝ) * (if S x then 1 else 0)) :=
    d.E_congr fun x _ => by split_ifs <;> norm_num
  rw [h, Dist.E_sub, Dist.E_const, Dist.E_const_mul]
  have h2 : d.E (fun x => if S x then (1 : ℝ) else 0) = d.P S := by
    unfold Dist.P
    exact d.E_congr fun x _ => by split_ifs <;> rfl
  rw [h2]
  ring

/-- **Fact 2.1** (Chernoff, lower tail).  If `X` is a sum of independent indicators with mean
`μ`, then `P(X ≤ μ/2) ≤ e^{-μ/8}`. -/
theorem chernoff_lower {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (d : ι → Dist Ω) (S : ι → Ω → Prop) :
    (Dist.pi d).P (fun e => ({i | S i (e i)}.ncard : ℝ) ≤ (∑ i, (d i).P (S i)) / 2)
      ≤ Real.exp (-(∑ i, (d i).P (S i)) / 8) := by
  classical
  set μ : ℝ := ∑ i, (d i).P (S i) with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => (d i).P_nonneg _
  -- `f i x = 2^{-[S i x]}`, so that `∏ i, f i (e i) = 2^{-X(e)}`
  let f : ι → Ω → ℝ := fun i x => if S i x then 1 / 2 else 1
  have hcount : ∀ e : ι → Ω, ∏ i, f i (e i) = (1 / 2 : ℝ) ^ ({i | S i (e i)}.ncard) :=
    fun e => prod_half_eq_pow_ncard fun i => S i (e i)
  have hE1 : ∀ i, (d i).E (f i) = 1 - (d i).P (S i) / 2 := fun i => (d i).E_half_indicator (S i)
  -- `E 2^{-X} = ∏ (1 - p_i/2) ≤ e^{-μ/2}`
  have hE : (Dist.pi d).E (fun e => ∏ i, f i (e i)) ≤ Real.exp (-(μ / 2)) := by
    rw [Dist.pi_E_prod]
    calc ∏ i, (d i).E (f i) ≤ ∏ i, Real.exp (-((d i).P (S i) / 2)) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · rw [hE1]
            have := (d i).P_le_one (S i)
            linarith
          · rw [hE1]
            have := Real.add_one_le_exp (-((d i).P (S i) / 2))
            linarith
      _ = Real.exp (-(μ / 2)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
  -- Markov's inequality for `2^{-X}` at level `2^{-μ/2}`
  set a : ℝ := Real.exp (-(μ / 2 * Real.log 2)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hf0 : ∀ e : ι → Ω, 0 ≤ ∏ i, f i (e i) := fun e =>
    Finset.prod_nonneg fun i _ => by
      simp only [f]
      split_ifs <;> norm_num
  have hmk := (Dist.pi d).markov hf0 ha0
  have hsub : (Dist.pi d).P (fun e => ({i | S i (e i)}.ncard : ℝ) ≤ μ / 2)
      ≤ (Dist.pi d).P (fun e => a ≤ ∏ i, f i (e i)) := by
    refine Dist.P_mono _ fun e _ he => ?_
    rw [hcount, half_pow_eq_exp, ha]
    apply Real.exp_le_exp.mpr
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hfin : Real.exp (-(μ / 2)) / a ≤ Real.exp (-μ / 8) := by
    rw [ha, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    nlinarith
  calc (Dist.pi d).P (fun e => ({i | S i (e i)}.ncard : ℝ) ≤ μ / 2)
      ≤ (Dist.pi d).P (fun e => a ≤ ∏ i, f i (e i)) := hsub
    _ ≤ (Dist.pi d).E (fun e => ∏ i, f i (e i)) / a := hmk
    _ ≤ Real.exp (-(μ / 2)) / a := div_le_div_of_nonneg_right hE ha0.le
    _ ≤ Real.exp (-μ / 8) := hfin

/-! ### Elementary counting bounds -/

/-- `x^{b+1} + (b+1) x^b ≤ (x+1)^{b+1}` for `x ≥ 0`. -/
theorem pow_succ_add_le (x : ℝ) (hx : 0 ≤ x) (b : ℕ) :
    x ^ (b + 1) + (b + 1) * x ^ b ≤ (x + 1) ^ (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : (x + 1) ^ (b + 1 + 1) = (x + 1) ^ (b + 1) * (x + 1) := pow_succ _ _
    have h2 : (x ^ (b + 1) + (b + 1) * x ^ b) * (x + 1) ≤ (x + 1) ^ (b + 1) * (x + 1) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h3 : (0 : ℝ) ≤ (b + 1) * x ^ b := by positivity
    have h4 : (x ^ (b + 1) + (b + 1) * x ^ b) * (x + 1)
        = x ^ (b + 1 + 1) + ((b : ℝ) + 1 + 1) * x ^ (b + 1) + (b + 1) * x ^ b := by ring
    push_cast
    linarith

/-- `∑_{j < D} j^b ≤ D^{b+1} / (b + 1)`. -/
theorem sum_range_pow_le (D b : ℕ) :
    (∑ j ∈ range D, (j : ℝ) ^ b) ≤ (D : ℝ) ^ (b + 1) / (b + 1) := by
  have hb : (0 : ℝ) < b + 1 := by positivity
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have h := pow_succ_add_le (D : ℝ) (Nat.cast_nonneg D) b
    rw [le_div_iff₀ hb] at ih ⊢
    push_cast
    linarith

/-- `∑_{j ≤ d} C(N, j) ≤ (eN/d)^d` for `N ≥ d ≥ 1` (the last step of Fact 2.2). -/
theorem sum_choose_le (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    (∑ j ∈ range (d + 1), (N.choose j : ℝ)) ≤ (Real.exp 1 * N / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hd hdN)
  set x : ℝ := d / N with hx
  have hx0 : 0 < x := div_pos hd0 hN0
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hN0]
    exact_mod_cast hdN
  -- `x^d ∑_{j ≤ d} C(N, j) ≤ ∑_{j ≤ N} C(N, j) x^j`
  have h1 : x ^ d * (∑ j ∈ range (d + 1), (N.choose j : ℝ))
      ≤ ∑ j ∈ range (N + 1), x ^ j * (N.choose j : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ range (d + 1), x ^ d * (N.choose j : ℝ)
        ≤ ∑ j ∈ range (d + 1), x ^ j * (N.choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 hj')
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ range (N + 1), x ^ j * (N.choose j : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ => by positivity
  -- `= (1 + x)^N`
  have h2 : ∑ j ∈ range (N + 1), x ^ j * (N.choose j : ℝ) = (x + 1) ^ N := by
    rw [add_pow]
    simp
  -- `≤ e^{xN} = e^d`
  have h3 : (x + 1) ^ N ≤ Real.exp d := by
    calc (x + 1) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
      _ = Real.exp (N * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp d := by
          rw [hx]
          congr 1
          field_simp
  have h4 : (Real.exp 1 * N / d) ^ d = Real.exp d / x ^ d := by
    rw [hx, div_pow, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
    field_simp
  rw [h4, le_div_iff₀ (pow_pos hx0 d), mul_comm]
  linarith

end GenSort
