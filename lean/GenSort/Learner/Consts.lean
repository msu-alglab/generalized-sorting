import Mathlib

/-!
# The constants of the learner (Appendix A)

The constants are those of the paper, except that `h₀`, `C_fit` are replaced by slightly larger
explicit integers so that every inequality between the constants is a statement about rational
numbers (the paper's `h₀ = ⌈288 C₀ / (e τ)⌉` involves `e`; here `h₀ = 144 C₀ / τ`, which is
larger because `e ≥ 2`).  The theorems only claim `O(·)` bounds, so this does not change them.
-/

namespace GenSort

/-- `b₀ = 143`: references per star in the rank correction. -/
def b0 : ℕ := 143

/-- `h = 71`: peers per owner in the deployment. -/
def hPeers : ℕ := 71

/-- `1/τ = 72 b₀ = 10296`; the scan threshold is `k = ⌊τ D⌋`. -/
def tauInv : ℕ := 72 * b0

/-- `C₀ = 2^19`: records per class, `N = C₀ (q + 1)`. -/
def C0 : ℕ := 2 ^ 19

/-- `h₀ = 144 C₀ / τ`: bound on the expected number of pilots per star. -/
def h0 : ℕ := 144 * C0 * tauInv

/-- `D* = ⌈1/τ⌉`: the smallest capacity treated by a correction. -/
def Dstar : ℕ := tauInv

/-- The scan threshold `k = ⌊τ D⌋` of a class with capacity `D`. -/
def kOf (D : ℕ) : ℕ := D / tauInv

/-- The bound `q = ⌊2n / (k + 1)⌋` on the number of retained records. -/
def qOf (n D : ℕ) : ℕ := 2 * n / (kOf D + 1)

/-- The number of records `N = C₀ (q + 1)` that a complete class uses. -/
def NOf (n D : ℕ) : ℕ := C0 * (qOf n D + 1)

end GenSort
