import GenSort.LowerBound.Kraft

/-!
# The numeric inequality in the proof of Theorem 1.2

The paper has to check `(2/3) (1/b) log₂ b! ≥ (1/6) log₂ (1.5 b + 3.5)` for all `b ≥ 3`, that is,
`(1.5 b + 3.5)^b ≤ (b!)^4`.  The paper does this with decimals for `3 ≤ b ≤ 7` and with
`b! ≥ (b/e)^b` for `b ≥ 8`.  Here one exact argument covers all `b ≥ 3`:

  `(b!)² ≥ b^b`   (pair the factors `k + 1` and `b - k`),   and   `1.5 b + 3.5 ≤ b²`,

so `(1.5 b + 3.5)^b ≤ (b²)^b = (b^b)² ≤ (b!)^4`.
-/

namespace GenSort

open Nat

/-- `b^b ≤ (b!)²`: in `(b!)² = ∏_{k < b} (k + 1) (b - k)` every factor is at least `b`. -/
theorem pow_self_le_factorial_sq (b : ℕ) : b ^ b ≤ (b !) ^ 2 := by
  have h1 : ∏ k ∈ Finset.range b, (k + 1) = b ! := Finset.prod_range_add_one_eq_factorial b
  have h2 : ∏ k ∈ Finset.range b, (b - 1 - k + 1) = b ! := by
    rw [Finset.prod_range_reflect (fun k => k + 1) b, h1]
  calc b ^ b = ∏ _k ∈ Finset.range b, b := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range b, ((k + 1) * (b - 1 - k + 1)) := by
        refine Finset.prod_le_prod fun k hk => ?_
        rw [Finset.mem_range] at hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
        have e : k + j + 1 - 1 - k + 1 = j + 1 := by omega
        rw [e]
        nlinarith [Nat.zero_le (k * j)]
    _ = (b !) ^ 2 := by rw [Finset.prod_mul_distrib, h1, h2, sq]

/-- `(1.5 b + 3.5)^b ≤ (b!)^4` for `b ≥ 3`. -/
theorem pow_le_factorial_pow_four (b : ℕ) (hb : 3 ≤ b) :
    ((3 * (b : ℝ) + 7) / 2) ^ b ≤ ((b ! : ℕ) : ℝ) ^ 4 := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (3 * (b : ℝ) + 7) / 2 ≤ (b : ℝ) ^ 2 := by nlinarith
  have h2 : (b : ℝ) ^ b ≤ ((b ! : ℕ) : ℝ) ^ 2 := by exact_mod_cast pow_self_le_factorial_sq b
  calc ((3 * (b : ℝ) + 7) / 2) ^ b ≤ ((b : ℝ) ^ 2) ^ b := pow_le_pow_left₀ (by positivity) h1 b
    _ = ((b : ℝ) ^ b) ^ 2 := pow_right_comm _ _ _
    _ ≤ (((b ! : ℕ) : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = ((b ! : ℕ) : ℝ) ^ 4 := by ring

/-- `b log₂ (1.5 b + 3.5) ≤ 4 log₂ b!` for `b ≥ 3`; this is the paper's
`(2/3) (1/b) log₂ b! ≥ (1/6) log₂ (1.5 b + 3.5)`. -/
theorem mul_logb_le_four_mul_logb_factorial (b : ℕ) (hb : 3 ≤ b) :
    (b : ℝ) * Real.logb 2 ((3 * (b : ℝ) + 7) / 2) ≤ 4 * Real.logb 2 ((b ! : ℕ) : ℝ) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (pow_le_factorial_pow_four b hb)
  rw [Real.logb_pow, Real.logb_pow] at h
  exact_mod_cast h

end GenSort
