import GenSort.Learner.Lemma32Spec

/-!
# Lemma 3.2, part 0: the arithmetic of one class (Section 4.2)

Facts about a class that is treated by a correction: equation (3) (`n D ≤ 2 f`, `D ≤ n`),
the batch size, equation (4), and the bounds (5) on `q` and `N`.  Everything here is
deterministic.
-/

namespace GenSort

namespace L32

variable {n : ℕ}

/-! ### Natural-number arithmetic -/

/-- `D = ⌈f/n⌉` satisfies `f ≤ n D`. -/
theorem le_mul_ceil {n f D : ℕ} (hn : 0 < n) (hD : D = (f + n - 1) / n) : f ≤ n * D := by
  have h2 : f + n - 1 < n * ((f + n - 1) / n + 1) := Nat.lt_mul_div_succ (f + n - 1) hn
  rw [← hD, Nat.mul_succ] at h2
  omega

/-- Equation (3): for `D = ⌈f/n⌉ ≥ 2` and `f ≤ n²` we have `n D ≤ 2 f` and `D ≤ n`. -/
theorem ceil_facts {n f D : ℕ} (hn : 0 < n) (hf : 0 < f) (hfn : f ≤ n * n)
    (hD : D = (f + n - 1) / n) (hD2 : 2 ≤ D) : n * D ≤ 2 * f ∧ D ≤ n := by
  have h1 : n * D ≤ f + n - 1 := by rw [hD]; exact Nat.mul_div_le _ _
  have h3 : n * 2 ≤ n * D := Nat.mul_le_mul_left n hD2
  refine ⟨by omega, ?_⟩
  by_contra hlt
  have h4 : n * (n + 1) ≤ n * D := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_succ] at h4
  omega

theorem tauInv_pos : 0 < tauInv := by decide

theorem two_le_Dstar : 2 ≤ Dstar := by decide

/-- `k + 1 > τ D`. -/
theorem lt_tauInv_mul (D : ℕ) : D < tauInv * (kOf D + 1) :=
  Nat.lt_mul_div_succ D tauInv_pos

/-- Equation (5): `D q ≤ 2n/τ`. -/
theorem mul_qOf_le (n D : ℕ) : D * qOf n D ≤ 2 * n * tauInv := by
  have h1 := lt_tauInv_mul D
  have h2 : qOf n D * (kOf D + 1) ≤ 2 * n := Nat.div_mul_le_self _ _
  calc D * qOf n D ≤ tauInv * (kOf D + 1) * qOf n D := Nat.mul_le_mul_right _ h1.le
    _ = tauInv * (qOf n D * (kOf D + 1)) := by ring
    _ ≤ tauInv * (2 * n) := Nat.mul_le_mul_left _ h2
    _ = 2 * n * tauInv := by ring

/-- Equation (5): `D N ≤ 3 C₀ n/τ`. -/
theorem mul_NOf_le {n D : ℕ} (hD : D ≤ n) : D * NOf n D ≤ 3 * C0 * n * tauInv := by
  unfold NOf
  have h1 := mul_qOf_le n D
  have h3 : D ≤ n * tauInv := hD.trans (Nat.le_mul_of_pos_right n tauInv_pos)
  calc D * (C0 * (qOf n D + 1)) = C0 * (D * qOf n D + D) := by ring
    _ ≤ C0 * (2 * n * tauInv + n * tauInv) := Nat.mul_le_mul_left _ (Nat.add_le_add h1 h3)
    _ = 3 * C0 * n * tauInv := by ring

/-! ### Real-number arithmetic of a batch

`f` cells, capacity `D`, `s = √t`, batch size `m = ⌊f s / D⌋`. -/

/-- `m ≤ n √t`. -/
theorem batch_le {f D m n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hD : 0 < D) (hf : f ≤ n * D)
    (hm : (m : ℝ) ≤ f * s / D) : (m : ℝ) ≤ n * s := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hf' : (f : ℝ) ≤ n * D := by exact_mod_cast hf
  calc (m : ℝ) ≤ f * s / D := hm
    _ ≤ (n * D) * s / D := by gcongr
    _ = n * s := by field_simp

/-- Equation (4): `t f ≤ D √t (m + 1)`. -/
theorem eq4 {f D m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hD : 0 < D) (hm : (f : ℝ) * s / D < m + 1) :
    s * s * f ≤ D * s * (m + 1) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_lt_iff₀ hD'] at hm
  nlinarith [mul_le_mul_of_nonneg_left hm.le hs]

/-- Equation (4), divided: `t f / (m + 1) ≤ D √t`. -/
theorem eq4' {f D m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hD : 0 < D) (hm : (f : ℝ) * s / D < m + 1) :
    s * s * f / (m + 1) ≤ D * s := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [div_le_iff₀ hm1]
  exact eq4 hs hD hm

/-- `m / f ≤ √t / D`. -/
theorem batch_div_le {f D m : ℕ} {s : ℝ} (hD : 0 < D) (hf : 0 < f)
    (hm : (m : ℝ) ≤ f * s / D) : (m : ℝ) / f ≤ s / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  rw [div_le_iff₀ hf']
  calc (m : ℝ) ≤ f * s / D := hm
    _ = s / D * f := by ring

/-- The head tests: `m² |B| D² / f² ≤ t |B|`. -/
theorem headtest_le {f D m b : ℕ} {s : ℝ} (hD : 0 < D) (hf : 0 < f)
    (hm : (m : ℝ) ≤ f * s / D) :
    (m : ℝ) ^ 2 * b * (D : ℝ) ^ 2 / (f : ℝ) ^ 2 ≤ s * s * b := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (m : ℝ) * D ≤ f * s := by
    rw [le_div_iff₀ hD'] at hm; exact hm
  have h2 : ((m : ℝ) * D) ^ 2 ≤ (f * s) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) h1
  rw [div_le_iff₀ (by positivity)]
  calc (m : ℝ) ^ 2 * b * (D : ℝ) ^ 2 = ((m : ℝ) * D) ^ 2 * b := by ring
    _ ≤ (f * s) ^ 2 * b := by gcongr
    _ = s * s * b * (f : ℝ) ^ 2 := by ring

/-- The constant `C₁ = 6 C₀/τ + 32` of Section 7.2. -/
def C1 : ℕ := 6 * C0 * tauInv + 32

/-- Section 7.2: if `Z_i ≥ C₁ n √t_i`, the expected number of records is at least `2N + 31`. -/
theorem mean_records {f D m n b N : ℕ} {s : ℝ} (hD : 0 < D) (hDn : D ≤ n) (hf : 0 < f)
    (hb : b ≤ f) (hm : (f : ℝ) * s / D < m + 1) (hN : D * N ≤ 3 * C0 * n * tauInv)
    (hbig : (C1 : ℝ) * n ≤ s * b) :
    (2 * N + 31 : ℝ) ≤ m * b / f := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hb' : (b : ℝ) ≤ f := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hDn' : (D : ℝ) ≤ n := by exact_mod_cast hDn
  have hN' : (D : ℝ) * N ≤ 3 * C0 * n * tauInv := by exact_mod_cast hN
  rw [div_lt_iff₀ hD'] at hm
  have hC1 : (C1 : ℝ) = 6 * C0 * tauInv + 32 := by simp [C1]
  rw [hC1] at hbig
  -- `(2N + 32) D ≤ s b`
  have h1 : (2 * N + 32 : ℝ) * D ≤ s * b := by nlinarith
  -- `f s b - D b ≤ m b D`
  have h2 : (f : ℝ) * s * b - D * b ≤ m * b * D := by nlinarith [mul_le_mul_of_nonneg_right hm.le hb0]
  -- `(2N + 31) f D ≤ m b D`
  have h3 : (2 * N + 31 : ℝ) * f * D ≤ m * b * D := by
    have h4 : (2 * N + 32 : ℝ) * D * f ≤ s * b * f := mul_le_mul_of_nonneg_right h1 hf'.le
    have h5 : (D : ℝ) * b ≤ D * f := mul_le_mul_of_nonneg_left hb' hD'.le
    nlinarith
  rw [le_div_iff₀ hf']
  exact le_of_mul_le_mul_right h3 hD'

/-- `t ≤ √t` for `t ≤ 1`. -/
theorem le_sqrt_of_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ Real.sqrt t := by
  have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 h1
  have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt h0).symm
    _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left hs hs0
    _ = Real.sqrt t := mul_one _

end L32

end GenSort
