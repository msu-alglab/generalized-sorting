import GenSort.Core.Dist

/-!
# Lemma 2.4 (uniform deviation)

The proof follows Appendix B of the paper.

1. *Second sample* (`Dev.second_sample`, `Dev.first_step`).  For a fixed set `C` the number of
   points of a second sample outside `C` has variance at most `N / 4`, so by Chebyshev it is
   larger than `N (d(Ω ∖ C) - ξ / 2)` with probability at least `1 / 2`.  Hence the probability
   in question is at most twice the probability that some `C` separates the two samples by
   more than `N ξ / 2`.
2. *Symmetrization* (`Dev.swap`, `Dev.symmetrize`).  Exchanging the two samples at a set of
   positions preserves the weight of a pair of samples.
3. *Traces* (`Dev.trace_bound`).  For a fixed pair of samples only the trace of `C` on the at most
   `2N` sample points matters, and a union bound over the traces applies.
4. *Signs* (`Dev.sign_tail`).  Hoeffding's bound for a sum of independent uniform signs with
   coefficients in `[-1, 1]`.
-/

noncomputable section

namespace GenSort

open Finset

namespace Dev

variable {Ω : Type}

/-! ### Counting the sample points outside a set -/

/-- The indicator of `x ∉ C`. -/
def ind [DecidableEq Ω] (C : Finset Ω) (x : Ω) : ℝ := if x ∉ C then 1 else 0

/-- The number of sample points outside `C`. -/
def miss [DecidableEq Ω] {N : ℕ} (e : Fin N → Ω) (C : Finset Ω) : ℝ := ∑ k, ind C (e k)

theorem ind_sq [DecidableEq Ω] (C : Finset Ω) (x : Ω) : ind C x ^ 2 = ind C x := by
  unfold ind; split_ifs <;> norm_num

theorem abs_ind_sub_le [DecidableEq Ω] (C : Finset Ω) (x y : Ω) : |ind C x - ind C y| ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_inter [DecidableEq Ω] {S C : Finset Ω} {y : Ω} (hy : y ∈ S) : ind (C ∩ S) y = ind C y := by
  simp [ind, hy]

theorem ncard_eq_miss [DecidableEq Ω] {N : ℕ} (e : Fin N → Ω) (C : Finset Ω) :
    (({k | e k ∉ C} : Set (Fin N)).ncard : ℝ) = miss e C := by
  have h : ({k | e k ∉ C} : Set (Fin N))
      = ((univ.filter fun k => e k ∉ C : Finset (Fin N)) : Set (Fin N)) := by
    ext k; simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter]
  simp [miss, ind]

theorem ind_E [Fintype Ω] [DecidableEq Ω] (d : Dist Ω) (C : Finset Ω) : d.E (ind C) = d.P (fun x => x ∉ C) := by
  rw [Dist.P_def]
  simp only [Dist.E, ind, mul_ite, mul_one, mul_zero]

/-! ### Step 1: the second sample -/

/-- Functions of two different coordinates of a product distribution are uncorrelated. -/
theorem pi_E_mul_of_ne [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Dist Ω) {k l : ι}
    (hkl : k ≠ l) (g h : Ω → ℝ) :
    (Dist.pi d).E (fun e => g (e k) * h (e l)) = (d k).E g * (d l).E h := by
  have key := Dist.pi_E_prod d
    (fun i x => (if i = k then g x else 1) * (if i = l then h x else 1))
  have h1 : ∀ e : ι → Ω,
      (∏ i, (if i = k then g (e i) else 1) * (if i = l then h (e i) else 1))
        = g (e k) * h (e l) := fun e => by
    rw [Finset.prod_mul_distrib]
    simp
  have h2 : (∏ i, (d i).E fun x => (if i = k then g x else 1) * (if i = l then h x else 1))
      = (d k).E g * (d l).E h := by
    have h3 : ∀ i, ((d i).E fun x => (if i = k then g x else 1) * (if i = l then h x else 1))
        = (if i = k then (d i).E g else 1) * (if i = l then (d i).E h else 1) := by
      intro i
      by_cases hik : i = k
      · subst hik
        simp [hkl]
      · by_cases hil : i = l
        · subst hil
          simp [hik]
        · simp [hik, hil]
    simp only [h3]
    rw [Finset.prod_mul_distrib]
    simp
  simp only [h1] at key
  rw [key, h2]

/-- The second moment of a sum of independent centred copies. -/
theorem iid_E_sq_sum [Fintype Ω] (d : Dist Ω) (N : ℕ) (g : Ω → ℝ) (hg : d.E g = 0) :
    (d.iid N).E (fun e => (∑ k, g (e k)) ^ 2) = N * d.E (fun x => g x ^ 2) := by
  have h1 : ∀ e : Fin N → Ω, (∑ k, g (e k)) ^ 2 = ∑ k, ∑ l, g (e k) * g (e l) := fun e => by
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ k : Fin N,
      (d.iid N).E (fun e => ∑ l, g (e k) * g (e l)) = d.E (fun x => g x ^ 2) := by
    intro k
    rw [Dist.E_sum, Finset.sum_eq_single k]
    · have h := Dist.pi_E_eval (fun _ : Fin N => d) k (fun x => g x ^ 2)
      simp only [sq] at h ⊢
      exact h
    · intro l _ hl
      have h := pi_E_mul_of_ne (fun _ : Fin N => d) (Ne.symm hl) g g
      simp only [hg, mul_zero] at h
      exact h
    · simp
  simp only [h1]
  rw [Dist.E_sum]
  simp only [h2]
  simp

/-- Chebyshev for the second sample: with probability at least `1 / 2` the empirical frequency
of the complement of `C` exceeds the true one minus `ξ / 2`. -/
theorem second_sample [Fintype Ω] [DecidableEq Ω] (d : Dist Ω) (C : Finset Ω) (N : ℕ) (ξ : ℝ) (hξ0 : 0 < ξ)
    (hN : 2 ≤ (N : ℝ) * ξ ^ 2) :
    1 / 2 ≤ (d.iid N).P (fun e => miss e C / N > d.P (fun x => x ∉ C) - ξ / 2) := by
  set p := d.P (fun x => x ∉ C) with hp
  have hNpos : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).eq_or_lt with h | h
    · rw [← h] at hN; norm_num at hN
    · exact h
  have hg : d.E (fun x => ind C x - p) = 0 := by
    rw [Dist.E_sub, Dist.E_const, ind_E, sub_self]
  have hvar : d.E (fun x => (ind C x - p) ^ 2) ≤ 1 / 4 := by
    have h1 : ∀ x, (ind C x - p) ^ 2 = (1 - 2 * p) * ind C x + p ^ 2 := fun x => by
      calc (ind C x - p) ^ 2 = ind C x ^ 2 - 2 * p * ind C x + p ^ 2 := by ring
        _ = (1 - 2 * p) * ind C x + p ^ 2 := by rw [ind_sq]; ring
    simp only [h1]
    rw [Dist.E_add, Dist.E_const_mul, Dist.E_const, ind_E, ← hp]
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hmom : (d.iid N).E (fun e => (miss e C - N * p) ^ 2) ≤ N / 4 := by
    have h1 : ∀ e : Fin N → Ω, miss e C - N * p = ∑ k, (ind C (e k) - p) := fun e => by
      simp [miss, Finset.sum_sub_distrib]
    simp only [h1]
    rw [iid_E_sq_sum d N (fun x => ind C x - p) hg]
    nlinarith
  have hmark := Dist.markov (d.iid N) (f := fun e => (miss e C - N * p) ^ 2)
    (fun e => sq_nonneg _) (a := (N * ξ / 2) ^ 2) (by positivity)
  have hbad : (d.iid N).P (fun e => ¬ (miss e C / N > p - ξ / 2)) ≤ 1 / 2 := by
    calc (d.iid N).P (fun e => ¬ (miss e C / N > p - ξ / 2))
        ≤ (d.iid N).P (fun e => (N * ξ / 2) ^ 2 ≤ (miss e C - N * p) ^ 2) := by
          refine Dist.P_mono _ fun e _ he => ?_
          have he' : miss e C / N ≤ p - ξ / 2 := not_lt.mp he
          rw [div_le_iff₀ hNpos] at he'
          have ha : 0 ≤ N * ξ / 2 := by positivity
          nlinarith [mul_nonneg (show 0 ≤ -(miss e C - N * p + N * ξ / 2) by linarith)
            (show 0 ≤ -(miss e C - N * p - N * ξ / 2) by linarith)]
      _ ≤ (d.iid N).E (fun e => (miss e C - N * p) ^ 2) / (N * ξ / 2) ^ 2 := hmark
      _ ≤ (N / 4) / (N * ξ / 2) ^ 2 := by gcongr
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hN hNpos.le]
  rw [Dist.P_not] at hbad
  linarith

/-- The probability of a violation is at most twice the probability that some `C` separates
the first sample from an independent second sample. -/
theorem first_step [Fintype Ω] [DecidableEq Ω] (d : Dist Ω) (𝒞 : Finset (Finset Ω)) (N : ℕ) (ξ : ℝ) (hξ0 : 0 < ξ)
    (hN : 2 ≤ (N : ℝ) * ξ ^ 2) :
    (d.iid N).P (fun e => ∃ C ∈ 𝒞, d.P (fun x => x ∉ C) > miss e C / N + ξ)
      ≤ 2 * ((d.iid N).prod (d.iid N)).P
          (fun x => ∃ C ∈ 𝒞, miss x.2 C - miss x.1 C > N * ξ / 2) := by
  classical
  have hNpos : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).eq_or_lt with h | h
    · rw [← h] at hN; norm_num at hN
    · exact h
  have hR : ((d.iid N).prod (d.iid N)).P
        (fun x => ∃ C ∈ 𝒞, miss x.2 C - miss x.1 C > N * ξ / 2)
      = (d.iid N).E (fun e => (d.iid N).P
          (fun e' => ∃ C ∈ 𝒞, miss e' C - miss e C > N * ξ / 2)) :=
    Dist.prod_E _ _ _
  rw [hR, ← Dist.E_const_mul]
  refine Dist.E_mono' _ fun e => ?_
  by_cases hb : ∃ C ∈ 𝒞, d.P (fun x => x ∉ C) > miss e C / N + ξ
  · rw [ite_eq_left hb]
    obtain ⟨C, hC, hgt⟩ := hb
    have h12 := second_sample d C N ξ hξ0 hN
    have hmono : (d.iid N).P (fun e' => miss e' C / N > d.P (fun x => x ∉ C) - ξ / 2)
        ≤ (d.iid N).P (fun e' => ∃ C ∈ 𝒞, miss e' C - miss e C > N * ξ / 2) := by
      refine Dist.P_mono _ fun e' _ he' => ⟨C, hC, ?_⟩
      have h : ξ / 2 < (miss e' C - miss e C) / N := by
        rw [sub_div]; linarith
      rw [lt_div_iff₀ hNpos] at h
      linarith
    linarith
  · rw [ite_eq_right hb]
    exact mul_nonneg (by norm_num) (Dist.P_nonneg _ _)

/-! ### Step 2: symmetrization -/

/-- Exchange the two samples at the positions where `s` is `true`. -/
def swap {N : ℕ} (s : Fin N → Bool) (x : (Fin N → Ω) × (Fin N → Ω)) :
    (Fin N → Ω) × (Fin N → Ω) :=
  (fun k => if s k then x.2 k else x.1 k, fun k => if s k then x.1 k else x.2 k)

theorem swap_swap {N : ℕ} (s : Fin N → Bool) (x : (Fin N → Ω) × (Fin N → Ω)) :
    swap s (swap s x) = x := by
  obtain ⟨a, b⟩ := x
  simp only [swap, Prod.mk.injEq]
  constructor <;> funext k <;> cases s k <;> simp

/-- The swap preserves the weight of a pair of independent samples. -/
theorem swap_w [Fintype Ω] (d : Dist Ω) {N : ℕ} (s : Fin N → Bool) (x : (Fin N → Ω) × (Fin N → Ω)) :
    ((d.iid N).prod (d.iid N)).w (swap s x) = ((d.iid N).prod (d.iid N)).w x := by
  obtain ⟨a, b⟩ := x
  simp only [Dist.prod, Dist.iid_w, swap]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases s k <;> simp [mul_comm]

theorem swap_E [Fintype Ω] (d : Dist Ω) {N : ℕ} (s : Fin N → Bool)
    (f : (Fin N → Ω) × (Fin N → Ω) → ℝ) :
    ((d.iid N).prod (d.iid N)).E (fun x => f (swap s x)) = ((d.iid N).prod (d.iid N)).E f := by
  simp only [Dist.E]
  refine Fintype.sum_equiv (Function.Involutive.toPerm (swap s) (swap_swap s)) _ _ fun x => ?_
  change _ = ((d.iid N).prod (d.iid N)).w (swap s x) * f (swap s x)
  rw [swap_w]

/-- Symmetrization: an expectation over a pair of independent samples does not change when the
two samples are exchanged at random positions. -/
theorem symmetrize [Fintype Ω] (d : Dist Ω) {N : ℕ} (U : Dist (Fin N → Bool))
    (f : (Fin N → Ω) × (Fin N → Ω) → ℝ) :
    ((d.iid N).prod (d.iid N)).E f
      = ((d.iid N).prod (d.iid N)).E (fun x => U.E (fun s => f (swap s x))) := by
  have h : ∀ x, U.E (fun s => f (swap s x)) = ∑ s, U.w s * f (swap s x) := fun x => rfl
  simp only [h]
  rw [Dist.E_sum]
  simp only [Dist.E_const_mul, swap_E]
  rw [← Finset.sum_mul, U.sum_one, one_mul]

/-! ### Step 4: independent uniform signs -/

/-- The sign attached to a swap bit. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- Independent uniform bits. -/
def bits (N : ℕ) : Dist (Fin N → Bool) := (Dist.uniform : Dist Bool).iid N

theorem bits_E_exp (N : ℕ) (Δ : Fin N → ℝ) (lam : ℝ) :
    (bits N).E (fun s => Real.exp (lam * ∑ k, sgn (s k) * Δ k))
      = ∏ k, Real.cosh (lam * Δ k) := by
  have h1 : ∀ s : Fin N → Bool, Real.exp (lam * ∑ k, sgn (s k) * Δ k)
      = ∏ k, Real.exp (lam * (sgn (s k) * Δ k)) := fun s => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp only [h1]
  have h2 := Dist.pi_E_prod (fun _ : Fin N => (Dist.uniform : Dist Bool))
    (fun k b => Real.exp (lam * (sgn b * Δ k)))
  refine h2.trans (Finset.prod_congr rfl fun k _ => ?_)
  rw [Dist.uniform_E, Real.cosh_eq]
  simp [sgn, add_comm]

/-- Hoeffding's bound for a sum of independent uniform signs with coefficients in `[-1, 1]`. -/
theorem sign_tail (N : ℕ) (Δ : Fin N → ℝ) (hΔ : ∀ k, |Δ k| ≤ 1) (ξ : ℝ) (hξ0 : 0 < ξ) :
    (bits N).P (fun s => ∑ k, sgn (s k) * Δ k > N * ξ / 2)
      ≤ Real.exp (-((N : ℝ) * ξ ^ 2) / 8) := by
  have hmgf : (bits N).E (fun s => Real.exp (ξ / 2 * ∑ k, sgn (s k) * Δ k))
      ≤ Real.exp (N * ξ ^ 2 / 8) := by
    rw [bits_E_exp]
    calc ∏ k, Real.cosh (ξ / 2 * Δ k) ≤ ∏ _k : Fin N, Real.exp (ξ ^ 2 / 8) := by
          refine Finset.prod_le_prod₀ (fun k _ => (Real.cosh_pos _).le) fun k _ => ?_
          refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
          have h1 : Δ k ^ 2 ≤ 1 := by
            have h := hΔ k
            rw [abs_le] at h
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ξ)]
      _ = Real.exp (N * ξ ^ 2 / 8) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1
          ring
  have hmark := Dist.markov (bits N) (f := fun s => Real.exp (ξ / 2 * ∑ k, sgn (s k) * Δ k))
    (fun s => (Real.exp_pos _).le) (a := Real.exp (ξ / 2 * (N * ξ / 2))) (Real.exp_pos _)
  calc (bits N).P (fun s => ∑ k, sgn (s k) * Δ k > N * ξ / 2)
      ≤ (bits N).P (fun s => Real.exp (ξ / 2 * (N * ξ / 2))
          ≤ Real.exp (ξ / 2 * ∑ k, sgn (s k) * Δ k)) := by
        refine Dist.P_mono _ fun s _ hs => ?_
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hs) (by positivity))
    _ ≤ (bits N).E (fun s => Real.exp (ξ / 2 * ∑ k, sgn (s k) * Δ k))
          / Real.exp (ξ / 2 * (N * ξ / 2)) := hmark
    _ ≤ Real.exp (N * ξ ^ 2 / 8) / Real.exp (ξ / 2 * (N * ξ / 2)) := by gcongr
    _ = Real.exp (-((N : ℝ) * ξ ^ 2) / 8) := by
        rw [← Real.exp_sub]
        congr 1
        ring

/-! ### Step 3: a union bound over the traces on the sample points -/

/-- After a swap, the difference of the two counts is a signed sum. -/
theorem miss_swap_sub [DecidableEq Ω] {N : ℕ} (s : Fin N → Bool) (x : (Fin N → Ω) × (Fin N → Ω))
    (C : Finset Ω) :
    miss (swap s x).2 C - miss (swap s x).1 C
      = ∑ k, sgn (s k) * (ind C (x.2 k) - ind C (x.1 k)) := by
  simp only [miss, swap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases s k <;> simp [sgn]

/-- For a fixed pair of samples, the fraction of swaps after which some `C` separates the two
samples is at most the number of traces times the Hoeffding bound. -/
theorem trace_bound [Fintype Ω] [DecidableEq Ω] (𝒞 : Finset (Finset Ω)) (N : ℕ) (ξ : ℝ) (hξ0 : 0 < ξ) (B : ℝ)
    (hB : ∀ S : Finset Ω, S.card ≤ 2 * N → (((𝒞.image fun C => C ∩ S).card : ℕ) : ℝ) ≤ B)
    (x : (Fin N → Ω) × (Fin N → Ω)) :
    (bits N).P (fun s => ∃ C ∈ 𝒞, miss (swap s x).2 C - miss (swap s x).1 C > N * ξ / 2)
      ≤ B * Real.exp (-((N : ℝ) * ξ ^ 2) / 8) := by
  classical
  set S : Finset Ω := univ.image x.1 ∪ univ.image x.2 with hS
  have hcard : S.card ≤ 2 * N := by
    calc S.card ≤ (univ.image x.1).card + (univ.image x.2).card := Finset.card_union_le _ _
      _ ≤ N + N := by
          gcongr <;> exact Finset.card_image_le.trans (by simp)
      _ = 2 * N := by ring
  have hx1 : ∀ k, x.1 k ∈ S := fun k => by simp [hS]
  have hx2 : ∀ k, x.2 k ∈ S := fun k => by simp [hS]
  calc (bits N).P (fun s => ∃ C ∈ 𝒞, miss (swap s x).2 C - miss (swap s x).1 C > N * ξ / 2)
      ≤ (bits N).P (fun s => ∃ T ∈ 𝒞.image (fun C => C ∩ S),
          ∑ k, sgn (s k) * (ind T (x.2 k) - ind T (x.1 k)) > N * ξ / 2) := by
        refine Dist.P_mono _ fun s _ ⟨C, hC, h⟩ => ⟨C ∩ S, Finset.mem_image_of_mem _ hC, ?_⟩
        rw [miss_swap_sub] at h
        simpa only [ind_inter (hx1 _), ind_inter (hx2 _)] using h
    _ ≤ ∑ T ∈ 𝒞.image (fun C => C ∩ S), (bits N).P (fun s =>
          ∑ k, sgn (s k) * (ind T (x.2 k) - ind T (x.1 k)) > N * ξ / 2) :=
        Dist.P_exists_le _ _ _
    _ ≤ ∑ _T ∈ 𝒞.image (fun C => C ∩ S), Real.exp (-((N : ℝ) * ξ ^ 2) / 8) :=
        Finset.sum_le_sum fun T _ =>
          sign_tail N _ (fun k => abs_ind_sub_le T (x.2 k) (x.1 k)) ξ hξ0
    _ = ((𝒞.image fun C => C ∩ S).card : ℝ) * Real.exp (-((N : ℝ) * ξ ^ 2) / 8) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B * Real.exp (-((N : ℝ) * ξ ^ 2) / 8) :=
        mul_le_mul_of_nonneg_right (hB S hcard) (Real.exp_pos _).le

end Dev

-- The hypothesis `hξ1 : ξ ≤ 1` of the paper's statement is not needed by the proof.
set_option linter.unusedVariables false in
/-- **Lemma 2.4** (uniform deviation).  Let `d` be a probability distribution on `Ω`, let
`e_1, …, e_N` be independent draws from `d`, and let `𝒞` be a family of subsets of `Ω` with at
most `B` distinct traces on every set of at most `2N` points.  If `0 < ξ ≤ 1` and `N ξ² ≥ 2`,
the probability that some `C ∈ 𝒞` has `d(Ω ∖ C) > d̂_N(Ω ∖ C) + ξ` is at most
`2 B e^{-N ξ² / 8}`, where `d̂_N(S) = |{k : e_k ∈ S}| / N`. -/
theorem uniform_deviation {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Dist Ω)
    (𝒞 : Finset (Finset Ω)) (N : ℕ) (ξ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hN : 2 ≤ (N : ℝ) * ξ ^ 2) (B : ℝ)
    (hB : ∀ S : Finset Ω, S.card ≤ 2 * N → (((𝒞.image fun C => C ∩ S).card : ℕ) : ℝ) ≤ B) :
    (d.iid N).P (fun e => ∃ C ∈ 𝒞,
        d.P (fun x => x ∉ C) > ({k | e k ∉ C}.ncard : ℝ) / N + ξ)
      ≤ 2 * B * Real.exp (-((N : ℝ) * ξ ^ 2) / 8) := by
  have h1 : (d.iid N).P (fun e => ∃ C ∈ 𝒞,
        d.P (fun x => x ∉ C) > ({k | e k ∉ C}.ncard : ℝ) / N + ξ)
      = (d.iid N).P (fun e => ∃ C ∈ 𝒞, d.P (fun x => x ∉ C) > Dev.miss e C / N + ξ) := by
    simp only [Dev.ncard_eq_miss]
  have h2 : ((d.iid N).prod (d.iid N)).P
        (fun x => ∃ C ∈ 𝒞, Dev.miss x.2 C - Dev.miss x.1 C > N * ξ / 2)
      ≤ B * Real.exp (-((N : ℝ) * ξ ^ 2) / 8) := by
    unfold Dist.P
    rw [Dev.symmetrize d (Dev.bits N)]
    exact Dist.E_le_of_forall_le _ fun x _ => Dev.trace_bound 𝒞 N ξ hξ0 B hB x
  rw [h1]
  refine (Dev.first_step d 𝒞 N ξ hξ0 hN).trans ?_
  linarith

end GenSort
