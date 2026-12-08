import GenSort.Extras.Prop112.Structure
import GenSort.Extras.Prop112.Code

/-!
# Proposition 11.2

Let `1 ≤ k ≤ n - 3`.  Every graph whose degree sequence has `k` entries `n - 1` and `n - k`
entries `k + 2` consists of `k` vertices adjacent to all others (the hubs) and a 2-regular graph
on the remaining `n - k` vertices, and has
`log₂ h(G) ≤ (k + 1) log₂ n + (2k + 1) log₂(2k + 1) + k + 1`.

* `Prop112/Structure.lean`: the hubs (`Prop112.exists_hubs`).
* `Prop112/Cut.lean`: the graph `R` on the non-hubs has `n - k` edges, and a Hamiltonian order
  leaves at most `k + 1` of them unused (`Prop112.card_cutSet_le`).
* `Prop112/Blocks.lean`: the at most `2k + 1` blocks (hubs and segments) of an order.
* `Prop112/Code.lean`: a Hamiltonian order is determined by a list of its unused edges, a
  description of the first vertex of each block, and one bit for each unused edge
  (`Prop112.rel_inj`); hence `h(G) ≤ n^(k+1) (2k+1)^(2k+1) 2^(k+1)` (`Prop112.numHam_le`).

The count follows the paper: the unused edges of `R` (at most `n^(k+1)` choices), the
arrangement of the segments and hubs (here at most `(2k+1)^(2k+1)` instead of `(2k+1)!`), and
the directions of the segments (`2^(k+1)`).  Instead of constructing the segments as the
components of `R` minus the unused edges, the proof gives an injection of the Hamiltonian orders
into codes and decodes position by position; see `Prop112/Code.lean`.
-/

namespace GenSort

/-- The bound of Proposition 11.2 in logarithmic form. -/
theorem Prop112.logb_numHam_le {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hle : numHam G ≤ n ^ (k + 1) * (2 * k + 1) ^ (2 * k + 1) * 2 ^ (k + 1)) :
    Real.logb 2 (numHam G) ≤
      (k + 1) * Real.logb 2 n + (2 * k + 1) * Real.logb 2 (2 * k + 1) + k + 1 := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ 2 * k + 1 := by linarith
  have hL1 : 0 ≤ Real.logb 2 n := Real.logb_nonneg h2 hn1
  have hL2 : 0 ≤ Real.logb 2 (2 * k + 1) := Real.logb_nonneg h2 hk1
  rcases Nat.eq_zero_or_pos (numHam G) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    positivity
  · have hle' : (numHam G : ℝ) ≤
        (n : ℝ) ^ (k + 1) * (2 * k + 1) ^ (2 * k + 1) * 2 ^ (k + 1) := by
      exact_mod_cast hle
    have hn0 : (n : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hk2 : (2 * (k : ℝ) + 1) ^ (2 * k + 1) ≠ 0 := by positivity
    have h22 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    calc Real.logb 2 (numHam G)
        ≤ Real.logb 2 ((n : ℝ) ^ (k + 1) * (2 * k + 1) ^ (2 * k + 1) * 2 ^ (k + 1)) :=
          Real.logb_le_logb_of_le h2 (by exact_mod_cast hpos) hle'
      _ = (k + 1) * Real.logb 2 n + (2 * k + 1) * Real.logb 2 (2 * k + 1) + k + 1 := by
          rw [Real.logb_mul (mul_ne_zero hn0 hk2) h22, Real.logb_mul hn0 hk2, Real.logb_pow,
            Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2]
          push_cast
          ring

/-- **Proposition 11.2.** -/
theorem proposition_11_2 : Proposition_11_2 := by
  intro n k hk hn G _ hdeg
  obtain ⟨H, hHcard, hadj, htwo⟩ := Prop112.exists_hubs n k hk hn G hdeg
  exact ⟨⟨H, hHcard, hadj, htwo⟩,
    Prop112.logb_numHam_le (by omega) G (Prop112.numHam_le G H hk hHcard htwo)⟩

end GenSort
