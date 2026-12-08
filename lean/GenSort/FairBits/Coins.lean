import GenSort.Core.Limit

/-!
# Fair coin flips and the limited rejection sampler (Section 9, "Random draws")

A draw below `U = n + 1` reads `ℓ = ⌈log₂ U⌉` fair bits and accepts their value if it is less
than `U`; such an attempt fails with probability less than `1/2`.  At most `b` attempts are
allowed; if all of them fail, a fallback algorithm is run.

The definitions `Alg.coins`, `Alg.bitsFor`, `Alg.attempt`, `Alg.sampler` are in
`GenSort/Core/Limit.lean`.  Here:

* `Alg.coins ℓ` (`ℓ` fair coin flips, read as a number below `2 ^ ℓ`) is uniform (`E_coins`),
  makes no comparisons and has only fair coin flips.
* `Alg.rej n` — the probability that an attempt (`Alg.attempt`) at a draw below `n + 1` fails;
  `0 ≤ rej n < 1/2`.
* `Alg.E_sampler`, `Alg.cost_sampler` — the semantics of the limited sampler: with
  `ε = rej n ^ b ≤ 2⁻ᵇ`, it is `(1 - ε) ·` (the average of the continuations) `+ ε ·` (fallback).
-/

namespace GenSort

namespace Alg

variable {V : Type} {α β : Type}

/-! ### General lemmas -/

theorem fairBits_bind {t : Alg V α} {f : α → Alg V β} (ht : t.FairBits)
    (hf : ∀ a, (f a).FairBits) : (t >>= f).FairBits := by
  induction t with
  | ret a => exact hf a
  | query x y k ih => exact fun b => ih b (ht b)
  | rand n k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩

theorem sum_range_two_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ w ∈ Finset.range (2 * N), g w
      = ∑ v ∈ Finset.range N, g (2 * v) + ∑ v ∈ Finset.range N, g (2 * v + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- A sum over `v < N` that takes the values `a v` for `v < U` and a constant `x` for the
other `N - U` indices. -/
theorem sum_range_dite (U N : ℕ) (hUN : U ≤ N) (a : Fin U → ℝ) (x : ℝ) :
    ∑ v ∈ Finset.range N, (if h : v < U then a ⟨v, h⟩ else x)
      = ∑ i, a i + ((N : ℝ) - U) * x := by
  induction N, hUN using Nat.le_induction with
  | base =>
    rw [Finset.sum_range fun v => if h : v < U then a ⟨v, h⟩ else x]
    simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, dite_eq_right (by omega)]
    push_cast
    ring

/-! ### Fair coin flips -/

section Coins

variable (o : V → V → Bool)

/-- A fair coin flip. -/
theorem E_rand_one (k : Fin 2 → Alg V α) (g : α → ℝ) :
    (rand 1 k).E o g = ((k 0).E o g + (k 1).E o g) / 2 := by
  have h := Fin.sum_univ_two fun i : Fin 2 => (k i).E o g
  rw [E_rand]
  norm_num
  rw [← h]

/-- The value of `ℓ` fair coin flips is uniform below `2 ^ ℓ`. -/
theorem E_coins (ℓ : ℕ) (g : ℕ → ℝ) :
    (coins ℓ : Alg V ℕ).E o g = (∑ v ∈ Finset.range (2 ^ ℓ), g v) / 2 ^ ℓ := by
  induction ℓ generalizing g with
  | zero => simp [coins]
  | succ ℓ ih =>
    rw [coins, E_rand_one]
    simp only [E_bind, E_ret, ih]
    rw [pow_succ' 2 ℓ, sum_range_two_mul]
    have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
    simp only [Fin.val_zero, Fin.val_one, add_zero]
    field_simp
    ring

@[simp] theorem cost_coins (ℓ : ℕ) : (coins ℓ : Alg V ℕ).cost o = 0 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp [coins, cost_bind, ih]

theorem outs_coins_subset (ℓ : ℕ) : (coins ℓ : Alg V ℕ).outs o ⊆ {v | v < 2 ^ ℓ} := by
  induction ℓ with
  | zero => simp [coins]
  | succ ℓ ih =>
    intro w hw
    simp only [coins, outs_rand, Set.mem_iUnion, mem_outs_bind, outs_ret,
      Set.mem_singleton_iff] at hw
    obtain ⟨c, v, hv, rfl⟩ := hw
    have h1 : v < 2 ^ ℓ := ih hv
    have h2 := c.isLt
    simp only [Set.mem_ofPred_eq, pow_succ]
    omega

theorem legal_coins (adj : V → V → Prop) (ℓ : ℕ) : (coins ℓ : Alg V ℕ).Legal adj := by
  induction ℓ with
  | zero => trivial
  | succ ℓ ih => exact fun c => legal_bind ih fun _ => trivial

theorem fairBits_coins (ℓ : ℕ) : (coins ℓ : Alg V ℕ).FairBits := by
  induction ℓ with
  | zero => trivial
  | succ ℓ ih => exact ⟨rfl, fun c => fairBits_bind ih fun _ => trivial⟩

theorem E_coins_bind (ℓ : ℕ) (f : ℕ → Alg V α) (g : α → ℝ) :
    (coins ℓ >>= f).E o g = (∑ v ∈ Finset.range (2 ^ ℓ), (f v).E o g) / 2 ^ ℓ := by
  rw [E_bind, E_coins]

theorem cost_coins_bind (ℓ : ℕ) (f : ℕ → Alg V α) :
    (coins ℓ >>= f).cost o = (∑ v ∈ Finset.range (2 ^ ℓ), (f v).cost o) / 2 ^ ℓ := by
  rw [cost_bind, cost_coins, zero_add, E_coins]

end Coins

/-! ### The number of bits of an attempt and its failure probability -/

theorem le_two_pow_bitsFor (n : ℕ) : n + 1 ≤ 2 ^ bitsFor n :=
  Nat.le_pow_clog one_lt_two _

theorem two_pow_bitsFor_lt (n : ℕ) : 2 ^ bitsFor n < 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bitsFor]
  · have h1 : 2 ^ (bitsFor n).pred < n + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
    have h2 : 0 < bitsFor n := Nat.clog_pos one_lt_two (by omega)
    have h3 : bitsFor n = (bitsFor n).pred + 1 := by
      rw [Nat.pred_eq_sub_one]; omega
    rw [h3, pow_succ]
    omega

/-- The probability that one attempt at a draw below `n + 1` fails. -/
noncomputable def rej (n : ℕ) : ℝ := 1 - (n + 1) / 2 ^ bitsFor n

theorem rej_nonneg (n : ℕ) : 0 ≤ rej n := by
  have h : ((n : ℝ) + 1) ≤ 2 ^ bitsFor n := by exact_mod_cast le_two_pow_bitsFor n
  have h2 : (0 : ℝ) < 2 ^ bitsFor n := by positivity
  rw [rej, sub_nonneg, div_le_one h2]
  exact h

/-- An attempt fails with probability less than `1/2`. -/
theorem rej_lt_half (n : ℕ) : rej n < 1 / 2 := by
  have h : (2 : ℝ) ^ bitsFor n < 2 * ((n : ℝ) + 1) := by exact_mod_cast two_pow_bitsFor_lt n
  have h2 : (0 : ℝ) < 2 ^ bitsFor n := by positivity
  have h3 : 1 / 2 < ((n : ℝ) + 1) / 2 ^ bitsFor n := by
    rw [lt_div_iff₀ h2]; linarith
  rw [rej]; linarith

theorem rej_pow_nonneg (n b : ℕ) : 0 ≤ rej n ^ b := pow_nonneg (rej_nonneg n) b

/-- All `b` attempts fail with probability at most `2⁻ᵇ`. -/
theorem rej_pow_le (n b : ℕ) : rej n ^ b ≤ 1 / 2 ^ b := by
  have h := pow_le_pow_left₀ (rej_nonneg n) (rej_lt_half n).le b
  rwa [div_pow, one_pow] at h

theorem rej_pow_le_one (n b : ℕ) : rej n ^ b ≤ 1 :=
  pow_le_one₀ (rej_nonneg n) (by linarith [rej_lt_half n])

/-! ### The limited rejection sampler -/

section Sampler

variable (o : V → V → Bool)

/-- One attempt, for a quantity `F` that averages over coin flips (the expectation of a
function of the output, or the expected number of comparisons): the attempt is accepted with
probability `1 - rej n`, and then its value is uniform below `n + 1`. -/
theorem lin_attempt (F : Alg V α → ℝ)
    (hF : ∀ (ℓ : ℕ) (f : ℕ → Alg V α),
      F (coins ℓ >>= f) = (∑ v ∈ Finset.range (2 ^ ℓ), F (f v)) / 2 ^ ℓ)
    (n : ℕ) (k : Fin (n + 1) → Alg V α) (rest : Alg V α) :
    F (attempt n k rest) = (1 - rej n) * ((∑ i, F (k i)) / (n + 1)) + rej n * F rest := by
  have h1 : ∀ v : ℕ, F (if h : v < n + 1 then k ⟨v, h⟩ else rest)
      = if h : v < n + 1 then F (k ⟨v, h⟩) else F rest := fun v => by split <;> rfl
  rw [attempt, hF]
  simp only [h1]
  rw [sum_range_dite (n + 1) (2 ^ bitsFor n) (le_two_pow_bitsFor n) (fun i => F (k i)) (F rest)]
  have hN : (0 : ℝ) < 2 ^ bitsFor n := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [rej]
  push_cast
  field_simp
  ring

/-- The limited sampler, for a quantity `F` that averages over coin flips: with
`ε = rej n ^ b`, it is `(1 - ε) ·` (the average of the continuations) `+ ε ·` (fallback). -/
theorem lin_sampler (F : Alg V α → ℝ)
    (hF : ∀ (ℓ : ℕ) (f : ℕ → Alg V α),
      F (coins ℓ >>= f) = (∑ v ∈ Finset.range (2 ^ ℓ), F (f v)) / 2 ^ ℓ)
    (n : ℕ) (k : Fin (n + 1) → Alg V α) (fb : Alg V α) (b : ℕ) :
    F (sampler n k fb b)
      = (1 - rej n ^ b) * ((∑ i, F (k i)) / (n + 1)) + rej n ^ b * F fb := by
  induction b with
  | zero => simp [sampler]
  | succ b ih =>
    rw [sampler, lin_attempt F hF, ih]
    ring

/-- **The limited sampler, expectations.**  With `ε = rej n ^ b ≤ 2⁻ᵇ` (see `rej_pow_le`), the
expectation of `g` after the limited draw is `(1 - ε)` times the average over the values
`i < n + 1` of the expectations after `k i`, plus `ε` times the expectation after the fallback. -/
theorem E_sampler (n : ℕ) (k : Fin (n + 1) → Alg V α) (fb : Alg V α) (b : ℕ) (g : α → ℝ) :
    (sampler n k fb b).E o g
      = (1 - rej n ^ b) * ((∑ i, (k i).E o g) / (n + 1)) + rej n ^ b * fb.E o g :=
  lin_sampler (fun t => t.E o g) (fun ℓ f => E_coins_bind o ℓ f g) n k fb b

/-- **The limited sampler, comparisons.**  The same for the expected number of comparisons. -/
theorem cost_sampler (n : ℕ) (k : Fin (n + 1) → Alg V α) (fb : Alg V α) (b : ℕ) :
    (sampler n k fb b).cost o
      = (1 - rej n ^ b) * ((∑ i, (k i).cost o) / (n + 1)) + rej n ^ b * fb.cost o :=
  lin_sampler (fun t => t.cost o) (fun ℓ f => cost_coins_bind o ℓ f) n k fb b

/-- Without the limit the sampler is the uniform draw: `rand n k` is the case `ε = 0`. -/
theorem E_sampler_eq_rand (n : ℕ) (k : Fin (n + 1) → Alg V α) (fb : Alg V α) (b : ℕ)
    (g : α → ℝ) :
    (sampler n k fb b).E o g
      = (1 - rej n ^ b) * (rand n k).E o g + rej n ^ b * fb.E o g :=
  E_sampler o n k fb b g

theorem outs_attempt_subset (n : ℕ) (k : Fin (n + 1) → Alg V α) (rest : Alg V α) :
    (attempt n k rest).outs o ⊆ (⋃ i, (k i).outs o) ∪ rest.outs o := by
  intro a ha
  obtain ⟨v, _, hv⟩ := (mem_outs_bind o).1 ha
  by_cases h : v < n + 1
  · rw [dite_eq_left h] at hv
    exact Or.inl (Set.mem_iUnion.2 ⟨_, hv⟩)
  · rw [dite_eq_right h] at hv
    exact Or.inr hv

/-- Every output of the limited sampler is an output of a continuation or of the fallback. -/
theorem outs_sampler_subset (n : ℕ) (k : Fin (n + 1) → Alg V α) (fb : Alg V α) (b : ℕ) :
    (sampler n k fb b).outs o ⊆ (⋃ i, (k i).outs o) ∪ fb.outs o := by
  induction b with
  | zero => exact Set.subset_union_right
  | succ b ih =>
    intro a ha
    rcases outs_attempt_subset o n k _ ha with h | h
    · exact Or.inl h
    · exact ih h

end Sampler

theorem legal_attempt {adj : V → V → Prop} {n : ℕ} {k : Fin (n + 1) → Alg V α} {rest : Alg V α}
    (hk : ∀ i, (k i).Legal adj) (hr : rest.Legal adj) : (attempt n k rest).Legal adj := by
  refine legal_bind (legal_coins adj _) fun v => ?_
  by_cases h : v < n + 1
  · rw [dite_eq_left h]; exact hk _
  · rw [dite_eq_right h]; exact hr

theorem legal_sampler {adj : V → V → Prop} {n : ℕ} {k : Fin (n + 1) → Alg V α} {fb : Alg V α}
    (hk : ∀ i, (k i).Legal adj) (hfb : fb.Legal adj) (b : ℕ) :
    (sampler n k fb b).Legal adj := by
  induction b with
  | zero => exact hfb
  | succ b ih => exact legal_attempt hk ih

theorem fairBits_attempt {n : ℕ} {k : Fin (n + 1) → Alg V α} {rest : Alg V α}
    (hk : ∀ i, (k i).FairBits) (hr : rest.FairBits) : (attempt n k rest).FairBits := by
  refine fairBits_bind (fairBits_coins _) fun v => ?_
  by_cases h : v < n + 1
  · rw [dite_eq_left h]; exact hk _
  · rw [dite_eq_right h]; exact hr

/-- The limited sampler has only fair coin flips, if its continuations and its fallback do. -/
theorem fairBits_sampler {n : ℕ} {k : Fin (n + 1) → Alg V α} {fb : Alg V α}
    (hk : ∀ i, (k i).FairBits) (hfb : fb.FairBits) (b : ℕ) : (sampler n k fb b).FairBits := by
  induction b with
  | zero => exact hfb
  | succ b ih => exact fairBits_attempt hk ih

end Alg

end GenSort
