import GenSort.Learner.Consts

/-!
# The numerical estimate of Lemma 5.2

With `N = C₀ (q + 1)`, `q ≥ 1`, `ξ = 1/36`, the failure probability
`δ = (eN/q)^q · 2 (2 e b₀ N / (q+1))^{q+1} · e^{-(N - q) ξ² / 8}` is at most `1/36`
(`Miss.delta_le`).  The estimate: `(eN/q)^q ≤ (2 e C₀)^q`, the second power is
`(2 e b₀ C₀)^{q+1}`, and `(N - q) ξ² / 8 ≥ 50 (q + 1)`, so `δ ≤ 2 x^{q+1}` with
`x = (2 e C₀)(2 e b₀ C₀) e^{-50} ≤ 2^{13} · 2^{38} / 2^{72} = 2^{-21}`.
-/

namespace GenSort

namespace Miss

/-- `e^{-50} ≤ 2^{-72}`, from `e ≥ 2.718`. -/
theorem exp_neg_fifty_le : Real.exp (-50) ≤ 1 / 2 ^ 72 := by
  have h1 : Real.exp 50 = Real.exp 1 ^ 50 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (2.718 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (2 : ℝ) ^ 72 ≤ Real.exp 1 ^ 50 :=
    calc (2 : ℝ) ^ 72 ≤ (2.718 : ℝ) ^ 50 := by norm_num
      _ ≤ Real.exp 1 ^ 50 := pow_le_pow_left₀ (by norm_num) h3 50
  rw [Real.exp_neg, h1, one_div]
  exact inv_anti₀ (by positivity) h2

/-- **The failure probability of Lemma 5.2 is at most `1/36`.**  Here `Nr` is `N = C₀ (q + 1)`
as a real number. -/
theorem delta_le (q : ℕ) (hq : 1 ≤ q) (Nr : ℝ) (hN : Nr = (C0 : ℝ) * (q + 1)) :
    (Real.exp 1 * Nr / q) ^ q *
        (2 * (Real.exp 1 * (2 * b0 * Nr) / (q + 1)) ^ (q + 1) *
          Real.exp (-((Nr - q) * (1 / 36 : ℝ) ^ 2) / 8)) ≤ 1 / 36 := by
  have hC0 : (C0 : ℝ) = 524288 := by norm_num [C0]
  have hb0 : (b0 : ℝ) = 143 := by norm_num [b0]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set E := Real.exp 1 with hE
  have hE1 : (2.718 : ℝ) < E := by
    have := Real.exp_one_gt_d9
    linarith
  have hE2 : E < 2.7183 := by
    have := Real.exp_one_lt_d9
    linarith
  have hE0 : 0 < E := by linarith
  have hEE : E * E < 7.39 := by nlinarith
  have hNr0 : 0 ≤ Nr := by
    rw [hN]
    positivity
  -- the first power: `eN/q ≤ 2 e C₀`
  have hA0 : 0 ≤ E * Nr / q := by positivity
  have hA : E * Nr / q ≤ 2 * E * C0 := by
    rw [div_le_iff₀ hq0, hN, hC0]
    nlinarith
  -- the second power: `2 e b₀ N / (q + 1) = 2 e b₀ C₀`
  have hBq : E * (2 * b0 * Nr) / (q + 1) = 2 * E * b0 * C0 := by
    rw [hN]
    field_simp
  -- the exponential: `(N - q) ξ² / 8 ≥ 50 (q + 1)`
  have hexp : Real.exp (-((Nr - q) * (1 / 36 : ℝ) ^ 2) / 8) ≤ (1 / 2 ^ 72 : ℝ) ^ (q + 1) :=
    calc Real.exp (-((Nr - q) * (1 / 36 : ℝ) ^ 2) / 8)
        ≤ Real.exp (((q + 1 : ℕ) : ℝ) * (-50)) := by
          apply Real.exp_le_exp.mpr
          rw [hN, hC0]
          push_cast
          nlinarith
      _ = Real.exp (-50) ^ (q + 1) := Real.exp_nat_mul _ _
      _ ≤ (1 / 2 ^ 72 : ℝ) ^ (q + 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_fifty_le _
  have ha1 : 1 ≤ 2 * E * C0 := by
    rw [hC0]
    nlinarith
  have hb1 : 0 ≤ 2 * E * b0 * C0 := by positivity
  -- the bracket `x = (2 e C₀)(2 e b₀ C₀) / 2^72`
  have hx : 2 * E * C0 * (2 * E * b0 * C0) * (1 / 2 ^ 72)
      = E * E * (4 * 143 * 524288 ^ 2 / 2 ^ 72) := by
    rw [hC0, hb0]
    ring
  have hx0 : 0 ≤ 2 * E * C0 * (2 * E * b0 * C0) * (1 / 2 ^ 72) := by positivity
  have hx1 : 2 * E * C0 * (2 * E * b0 * C0) * (1 / 2 ^ 72) ≤ 1 / 2 ^ 21 := by
    rw [hx]
    calc E * E * (4 * 143 * 524288 ^ 2 / 2 ^ 72)
        ≤ 7.39 * (4 * 143 * 524288 ^ 2 / 2 ^ 72) :=
          mul_le_mul_of_nonneg_right hEE.le (by positivity)
      _ ≤ 1 / 2 ^ 21 := by norm_num
  calc (E * Nr / q) ^ q * (2 * (E * (2 * b0 * Nr) / (q + 1)) ^ (q + 1) *
          Real.exp (-((Nr - q) * (1 / 36 : ℝ) ^ 2) / 8))
      ≤ (2 * E * C0) ^ q * (2 * (2 * E * b0 * C0) ^ (q + 1) * (1 / 2 ^ 72 : ℝ) ^ (q + 1)) := by
        rw [hBq]
        exact mul_le_mul (pow_le_pow_left₀ hA0 hA q)
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
    _ ≤ (2 * E * C0) ^ (q + 1) *
          (2 * (2 * E * b0 * C0) ^ (q + 1) * (1 / 2 ^ 72 : ℝ) ^ (q + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 (Nat.le_succ q)) (by positivity)
    _ = 2 * (2 * E * C0 * (2 * E * b0 * C0) * (1 / 2 ^ 72)) ^ (q + 1) := by
        have key : ∀ a b c : ℝ,
            a ^ (q + 1) * (2 * b ^ (q + 1) * c ^ (q + 1)) = 2 * (a * b * c) ^ (q + 1) := by
          intro a b c
          rw [mul_pow, mul_pow]
          ring
        exact key _ _ _
    _ ≤ 2 * (2 * E * C0 * (2 * E * b0 * C0) * (1 / 2 ^ 72)) :=
        mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hx0 (hx1.trans (by norm_num)) (Nat.succ_ne_zero q)) (by norm_num)
    _ ≤ 2 * (1 / 2 ^ 21) := mul_le_mul_of_nonneg_left hx1 (by norm_num)
    _ ≤ 1 / 36 := by norm_num

end Miss

end GenSort
