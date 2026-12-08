import GenSort.LowerBound.Chain
import GenSort.LowerBound.Numeric

/-!
# The graph of Theorem 1.2

`exists_graph_logb_numHam`: for `5n ≤ m ≤ C(n, 2)` there is a graph `G` with `n` vertices and
exactly `m` edges with `log₂ h(G) ≥ (1/6) n log₂ (2 + m/n)`.  Theorem 1.2 follows from this and
Lemma 10.1, both for trees (`LowerBound/Main.lean`) and for mixtures of trees
(`LowerBound/Mix.lean`).

Proof, following the paper.  For `n = 0` there is nothing to prove.  For `n ≥ 1` let
`b = ⌊2m / (3n)⌋`; then `3 ≤ b ≤ (n - 1) / 3`.  The chain of cliques `chainGraph n b` has at
most `(3/2) n b ≤ m` edges and at least `(b!)^⌊n/b⌋` Hamiltonian orders; adding edges up to
exactly `m` keeps these orders Hamiltonian.  As `3 b ⌊n/b⌋ ≥ 2n` and `2 + m/n ≤ 1.5 b + 3.5`,
the inequality `b log₂ (1.5 b + 3.5) ≤ 4 log₂ b!` finishes the proof.
-/

namespace GenSort

open Nat

/-- The arithmetic of `b = ⌊2m / (3n)⌋`. -/
theorem block_size_bounds {n m : ℕ} (hn : 0 < n) (h5 : 5 * n ≤ m) (hm : m ≤ n.choose 2) :
    3 ≤ 2 * m / (3 * n) ∧ 3 * n * (2 * m / (3 * n)) ≤ 2 * m ∧
      2 * m < 3 * n * (2 * m / (3 * n) + 1) ∧ 3 * (2 * m / (3 * n)) + 1 ≤ n := by
  have h3n : 0 < 3 * n := by omega
  have hbm : 3 * n * (2 * m / (3 * n)) ≤ 2 * m := Nat.mul_div_le _ _
  refine ⟨?_, hbm, Nat.lt_mul_div_succ _ h3n, ?_⟩
  · rw [Nat.le_div_iff_mul_le h3n]; omega
  · have hchoose : 2 * m ≤ n * (n - 1) := by
      rw [Nat.choose_two_right] at hm
      have := Nat.div_mul_le_self (n * (n - 1)) 2
      omega
    have h1 : n * (3 * (2 * m / (3 * n))) ≤ n * (n - 1) := by
      have e : n * (3 * (2 * m / (3 * n))) = 3 * n * (2 * m / (3 * n)) := by ring
      rw [e]; exact hbm.trans hchoose
    have h2 := Nat.le_of_mul_le_mul_left h1 hn
    omega

/-- `3 b ⌊n/b⌋ ≥ 2n` when `3b + 1 ≤ n`. -/
theorem two_mul_le_three_mul_block {n b : ℕ} (hb : 0 < b) (hbn : 3 * b + 1 ≤ n) :
    2 * n ≤ 3 * (b * (n / b)) := by
  have h := Nat.lt_mul_div_succ n hb
  rw [Nat.mul_add, mul_one] at h
  generalize b * (n / b) = c at h ⊢
  omega

/-- The real-number end of the proof of Theorem 1.2. -/
theorem lower_bound_numeric {n m b : ℕ} (hn : 0 < n) (hb3 : 3 ≤ b)
    (hmb : 2 * m < 3 * n * (b + 1)) (hq : 2 * n ≤ 3 * (b * (n / b))) :
    (1 / 6 : ℝ) * n * Real.logb 2 (2 + (m : ℝ) / n) ≤
      ((n / b : ℕ) : ℝ) * Real.logb 2 ((b ! : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have hmb' : (2 : ℝ) * m < 3 * n * (b + 1) := by exact_mod_cast hmb
  have hq' : (2 : ℝ) * n ≤ 3 * (b * ((n / b : ℕ) : ℝ)) := by exact_mod_cast hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq0 : (0 : ℝ) ≤ ((n / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle : 2 + (m : ℝ) / n ≤ (3 * (b : ℝ) + 7) / 2 := by
    have : (m : ℝ) / n ≤ (3 * (b : ℝ) + 3) / 2 := by
      rw [div_le_iff₀ hn']; nlinarith
    linarith
  have hL : Real.logb 2 (2 + (m : ℝ) / n) ≤ Real.logb 2 ((3 * (b : ℝ) + 7) / 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  have hU0 : 0 ≤ Real.logb 2 ((3 * (b : ℝ) + 7) / 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hbU := mul_logb_le_four_mul_logb_factorial b hb3
  calc (1 / 6 : ℝ) * n * Real.logb 2 (2 + (m : ℝ) / n)
      ≤ (1 / 6 : ℝ) * n * Real.logb 2 ((3 * (b : ℝ) + 7) / 2) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ (1 / 6 : ℝ) * (3 / 2 * (b * ((n / b : ℕ) : ℝ))) *
          Real.logb 2 ((3 * (b : ℝ) + 7) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hU0
    _ = ((n / b : ℕ) : ℝ) / 4 * ((b : ℝ) * Real.logb 2 ((3 * (b : ℝ) + 7) / 2)) := by ring
    _ ≤ ((n / b : ℕ) : ℝ) / 4 * (4 * Real.logb 2 ((b ! : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbU (by positivity)
    _ = ((n / b : ℕ) : ℝ) * Real.logb 2 ((b ! : ℕ) : ℝ) := by ring

/-- **The graph of Theorem 1.2.**  For `5n ≤ m ≤ C(n, 2)` there is a graph with `n` vertices,
exactly `m` edges and `log₂ h(G) ≥ (1/6) n log₂ (2 + m/n)`. -/
theorem exists_graph_logb_numHam (n m : ℕ) (h5 : 5 * n ≤ m) (hm : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ 0 < numHam G ∧
      (1 / 6 : ℝ) * n * Real.logb 2 (2 + (m : ℝ) / n) ≤ Real.logb 2 (numHam G) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no vertices: the bound is `0`, and the empty order is Hamiltonian
    have hm0 : m = 0 := by simpa using hm
    have hpos : 0 < numHam (⊥ : SimpleGraph (Fin 0)) := by
      classical
      rw [numHam_eq_card, Finset.card_pos]
      exact ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => x.elim0⟩⟩
    refine ⟨⊥, by simp [hm0], hpos, ?_⟩
    have h1 : (1 : ℝ) ≤ numHam (⊥ : SimpleGraph (Fin 0)) := by exact_mod_cast hpos
    simpa using Real.logb_nonneg (b := 2) (by norm_num) h1
  · obtain ⟨hb3, hbm, hmb, hbn⟩ := block_size_bounds hn h5 hm
    generalize 2 * m / (3 * n) = b at hb3 hbm hmb hbn
    have hb0 : 0 < b := by omega
    obtain ⟨G, hG0, hGm⟩ := exists_le_edgeSet_ncard_eq (chainGraph n b) m
      (chainGraph_card_edgeFinset_le n b m hb0 hbm) hm
    have hnum : (b !) ^ (n / b) ≤ numHam G :=
      (pow_factorial_le_numHam_chainGraph n b hb0).trans (numHam_mono hG0)
    have hpow : 0 < (b !) ^ (n / b) := Nat.pow_pos b.factorial_pos
    refine ⟨G, hGm, hpow.trans_le hnum, ?_⟩
    have hF : ((n / b : ℕ) : ℝ) * Real.logb 2 ((b ! : ℕ) : ℝ) ≤ Real.logb 2 (numHam G) := by
      rw [← Real.logb_pow]
      refine Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpow) ?_
      exact_mod_cast hnum
    exact (lower_bound_numeric hn hb3 hmb (two_mul_le_three_mul_block hb0 hbn)).trans hF

end GenSort
