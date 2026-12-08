import GenSort.Learner.Table

/-!
# What the fit must satisfy (Section 4.1, Lemma 4.1)

`fit live w` draws `C_fit · n` independent edges of `live`, each with probability proportional
to the natural-number weight `w`, compares them, and returns an order (as a position map) that
agrees with all sampled comparisons.  Lemma 4.1: the edges on which the returned order is wrong
have expected weight at most `2 ε_fit` times the total weight.
-/

namespace GenSort

/-- `1/ε_fit = 80 (2 + h₀)`: the accuracy of the fit. -/
def epsFitInv : ℕ := 80 * (2 + h0)

/-- `C_fit = 2^104`: the fit draws `C_fit · n` samples.  (The paper has `2^101` for its slightly
smaller `h₀`.) -/
def Cfit : ℕ := 2 ^ 104

/-- The requirements on the fit. -/
structure FitSpec {n : ℕ}
    (fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n))) :
    Prop where
  /-- The fit only compares edges of `live`. -/
  legal : ∀ (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ) (adj : Fin n → Fin n → Prop),
    (∀ e ∈ live, adj e.1 e.2) → (fit live w).Legal adj
  /-- The fit makes at most `C_fit · n` comparisons. -/
  cost : ∀ (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ) (π : Equiv.Perm (Fin n)),
    (fit live w).cost (ord π) ≤ Cfit * n
  /-- **Lemma 4.1.**  `E D_P ≤ 2 ε_fit A`: the expected weight of the edges on which the fitted
  order `P` disagrees with the hidden order is at most `2 ε_fit` times the total weight. -/
  err : ∀ (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ) (π : Equiv.Perm (Fin n)),
    (∀ e ∈ live, e.1 < e.2) → (∀ e ∈ live, 0 < w e) →
    (fit live w).E (ord π) (fun P =>
        ∑ e ∈ live.filter (fun e => ord P e.1 e.2 ≠ ord π e.1 e.2), (w e : ℝ))
      ≤ 2 / epsFitInv * ∑ e ∈ live, (w e : ℝ)

end GenSort
