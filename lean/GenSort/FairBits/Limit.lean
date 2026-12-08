import GenSort.FairBits.Coins
import GenSort.Statements

/-!
# Lemma 9.1: the limit on attempts

`Alg.limit b fb t` (defined in `GenSort/Core/Limit.lean`) runs the randomized comparison tree
`t` with fair random bits only: every uniform draw `rand n k` is replaced by the rejection
sampler with at most `b` attempts (`Alg.sampler`), and a draw that exhausts its attempts
abandons the run and continues with the fallback `fb`.

* `Alg.cost_limit_le`: if the fallback makes at most `M` comparisons in expectation, the limit
  adds at most `R · 2⁻ᵇ · M` comparisons in expectation, where `R = t.depthRand` bounds the
  number of draws on a run.
* `Alg.E_limit_le`: the limit does not increase the expectation of a nonnegative quantity that
  vanishes on abandoned runs (in the paper: the number of wrong predictions).
* `lemma_9_1`: with `(M + 1)(R + 1) ≤ 2ᵇ` (the paper takes `b = ⌈log₂ ((m + 1)(R + 1))⌉`) the
  limit adds less than one comparison (`Lemma_9_1`).
-/

namespace GenSort

namespace Alg

variable {V : Type} {α : Type}

@[simp] theorem limit_ret (b : ℕ) (fb : Alg V α) (a : α) : limit b fb (ret a) = ret a := rfl

@[simp] theorem limit_query (b : ℕ) (fb : Alg V α) (x y : V) (k : Bool → Alg V α) :
    limit b fb (query x y k) = query x y fun c => limit b fb (k c) := rfl

@[simp] theorem limit_rand (b : ℕ) (fb : Alg V α) (n : ℕ) (k : Fin (n + 1) → Alg V α) :
    limit b fb (rand n k) = sampler n (fun i => limit b fb (k i)) fb b := rfl

/-- The limited algorithm has only fair coin flips, if the fallback does. -/
theorem fairBits_limit (b : ℕ) {fb : Alg V α} (hfb : fb.FairBits) (t : Alg V α) :
    (limit b fb t).FairBits := by
  induction t with
  | ret a => trivial
  | query x y k ih => exact fun c => ih c
  | rand n k ih => exact fairBits_sampler ih hfb b

/-- The limited algorithm makes only legal comparisons, if `t` and the fallback do. -/
theorem legal_limit (b : ℕ) {adj : V → V → Prop} {fb t : Alg V α} (hfb : fb.Legal adj)
    (ht : t.Legal adj) : (limit b fb t).Legal adj := by
  induction t with
  | ret a => trivial
  | query x y k ih => exact ⟨ht.1, fun c => ih c (ht.2 c)⟩
  | rand n k ih => exact legal_sampler (fun i => ih i (ht i)) hfb b

/-- Every output of the limited algorithm is an output of `t` or of the fallback. -/
theorem outs_limit_subset (o : V → V → Bool) (b : ℕ) (fb t : Alg V α) :
    (limit b fb t).outs o ⊆ t.outs o ∪ fb.outs o := by
  induction t with
  | ret a => exact Set.subset_union_left
  | query x y k ih => exact ih (o x y)
  | rand n k ih =>
    intro a ha
    rcases outs_sampler_subset o n _ fb b ha with h | h
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      rcases ih i hi with h' | h'
      · exact Or.inl (Set.mem_iUnion.2 ⟨i, h'⟩)
      · exact Or.inr h'
    · exact Or.inr h

theorem depthRand_query_ge (o : V → V → Bool) (x y : V) (k : Bool → Alg V α) :
    (k (o x y)).depthRand ≤ (query x y k).depthRand := by
  rw [depthRand]
  cases o x y
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem depthRand_rand (n : ℕ) (k : Fin (n + 1) → Alg V α) :
    (rand n k).depthRand = 1 + Finset.univ.sup fun i => (k i).depthRand := rfl

theorem depthRand_le_sup (n : ℕ) (k : Fin (n + 1) → Alg V α) (i : Fin (n + 1)) :
    (k i).depthRand ≤ Finset.univ.sup fun i => (k i).depthRand :=
  Finset.le_sup (f := fun i => (k i).depthRand) (Finset.mem_univ i)

/-- **The cost of the limit on attempts.**  If the fallback makes at most `M` comparisons in
expectation, then the limited algorithm makes at most `R · 2⁻ᵇ · M` more comparisons in
expectation than `t`, where `R = t.depthRand` is the largest number of draws on a run: each
draw that is reached exhausts its `b` attempts with probability at most `2⁻ᵇ`. -/
theorem cost_limit_le (o : V → V → Bool) (b : ℕ) (fb : Alg V α) {M : ℝ} (hM : fb.cost o ≤ M)
    (t : Alg V α) : (limit b fb t).cost o ≤ t.cost o + t.depthRand * (M / 2 ^ b) := by
  have hM0 : 0 ≤ M := (cost_nonneg o fb).trans hM
  have hδ : 0 ≤ M / 2 ^ b := by positivity
  induction t with
  | ret a => simp [depthRand]
  | query x y k ih =>
    have h1 := ih (o x y)
    have h2 : ((k (o x y)).depthRand : ℝ) ≤ ((query x y k).depthRand : ℝ) := by
      exact_mod_cast depthRand_query_ge o x y k
    have h3 := mul_le_mul_of_nonneg_right h2 hδ
    simp only [limit_query, cost_query]
    linarith
  | rand n k ih =>
    set D : ℕ := Finset.univ.sup fun i => (k i).depthRand with hD
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- the average of the limited continuations
    have hsum : ∑ i, (limit b fb (k i)).cost o
        ≤ ∑ i, (k i).cost o + ((n : ℝ) + 1) * (D * (M / 2 ^ b)) := by
      calc ∑ i, (limit b fb (k i)).cost o
          ≤ ∑ i : Fin (n + 1), ((k i).cost o + D * (M / 2 ^ b)) := by
            refine Finset.sum_le_sum fun i _ => (ih i).trans ?_
            have hi : ((k i).depthRand : ℝ) ≤ D := by exact_mod_cast depthRand_le_sup n k i
            have := mul_le_mul_of_nonneg_right hi hδ
            linarith
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    have hA : (∑ i, (limit b fb (k i)).cost o) / ((n : ℝ) + 1)
        ≤ (∑ i, (k i).cost o) / ((n : ℝ) + 1) + D * (M / 2 ^ b) := by
      rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith
    have hA0 : 0 ≤ (∑ i, (limit b fb (k i)).cost o) / ((n : ℝ) + 1) :=
      div_nonneg (Finset.sum_nonneg fun i _ => cost_nonneg o _) hn.le
    have hε0 := rej_pow_nonneg n b
    have hε1 := rej_pow_le n b
    -- the abandoned runs
    have h1 : rej n ^ b * fb.cost o ≤ M / 2 ^ b := by
      calc rej n ^ b * fb.cost o ≤ (1 / 2 ^ b) * M :=
            mul_le_mul hε1 hM (cost_nonneg o fb) (by positivity)
        _ = M / 2 ^ b := by ring
    -- the runs that are not abandoned
    have h2 : (1 - rej n ^ b) * ((∑ i, (limit b fb (k i)).cost o) / ((n : ℝ) + 1))
        ≤ (∑ i, (limit b fb (k i)).cost o) / ((n : ℝ) + 1) := by
      have := mul_nonneg hε0 hA0
      linarith
    have hd : ((rand n k).depthRand : ℝ) = 1 + D := by
      rw [depthRand_rand]; push_cast; rfl
    rw [limit_rand, cost_sampler, hd, cost_rand]
    linarith

/-- **The limit does not increase a nonnegative quantity that vanishes on abandoned runs.**
This is the last claim of Lemma 9.1 of the paper in general form: there `g` is the number of
wrong predictions, and an abandoned run outputs the true directions. -/
theorem E_limit_le (o : V → V → Bool) (b : ℕ) (fb : Alg V α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hfb : fb.E o g ≤ 0) (t : Alg V α) : (limit b fb t).E o g ≤ t.E o g := by
  induction t with
  | ret a => exact le_rfl
  | query x y k ih => exact ih (o x y)
  | rand n k ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hε0 := rej_pow_nonneg n b
    have hε1 := rej_pow_le_one n b
    have hA : (∑ i, (limit b fb (k i)).E o g) / ((n : ℝ) + 1)
        ≤ (∑ i, (k i).E o g) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih i) hn.le
    have hB0 : 0 ≤ (∑ i, (k i).E o g) / ((n : ℝ) + 1) :=
      div_nonneg (Finset.sum_nonneg fun i _ => E_nonneg o _ fun a _ => hg a) hn.le
    have h1 : (1 - rej n ^ b) * ((∑ i, (limit b fb (k i)).E o g) / ((n : ℝ) + 1))
        ≤ (1 - rej n ^ b) * ((∑ i, (k i).E o g) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have h2 : rej n ^ b * fb.E o g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0 hfb
    have h3 := mul_nonneg hε0 hB0
    rw [limit_rand, E_sampler, E_rand]
    linarith

end Alg

open Alg in
/-- **Lemma 9.1** (the limit on attempts).  If `(M + 1)(R + 1) ≤ 2ᵇ`, where `R = t.depthRand`
bounds the number of draws on a run and the fallback makes at most `M` comparisons on every run
(the paper takes `b = ⌈log₂ ((m + 1)(R + 1))⌉`), then the limit of `b` attempts per draw adds
less than one comparison in expectation: at most `R · 2⁻ᵇ · M ≤ M R / ((M + 1)(R + 1)) < 1`.
Every output is an output of `t` or of the fallback, and the limit does not increase the
expectation of a nonnegative quantity that vanishes on the outputs of the fallback. -/
theorem lemma_9_1 : Lemma_9_1 := by
  intro V α t fb M b hfb hpow
  refine ⟨fairBits_limit b hfb t, fun adj ht hf => legal_limit b hf ht,
    fun o => outs_limit_subset o b fb t, fun o hM => ?_, fun o g hg hg0 => ?_⟩
  · have hM' : fb.cost o ≤ (M : ℝ) := (cost_le_maxCost o fb).trans (by exact_mod_cast hM)
    have h1 := cost_limit_le o b fb hM' t
    have hpow' : ((M : ℝ) + 1) * ((t.depthRand : ℝ) + 1) ≤ 2 ^ b := by exact_mod_cast hpow
    have hb0 : (0 : ℝ) < 2 ^ b := by positivity
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ t.depthRand := Nat.cast_nonneg _
    have h2 : (t.depthRand : ℝ) * ((M : ℝ) / 2 ^ b) < 1 := by
      rw [← mul_div_assoc, div_lt_one hb0]
      nlinarith
    linarith
  · have h0 : fb.E o g = 0 := (E_congr o fb (g' := fun _ => 0) hg0).trans (E_const o fb 0)
    exact E_limit_le o b fb hg h0.le t

/-- The number of attempts of the paper, `b = ⌈log₂ ((M + 1)(R + 1))⌉`, satisfies the hypothesis
of `Lemma_9_1`. -/
theorem le_two_pow_clog_attempts (M R : ℕ) :
    (M + 1) * (R + 1) ≤ 2 ^ Nat.clog 2 ((M + 1) * (R + 1)) :=
  Nat.le_pow_clog one_lt_two _

end GenSort
