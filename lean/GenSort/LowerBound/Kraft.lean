import GenSort.Statements

/-!
# Lemma 10.1: the information-theoretic lower bound

The paper fixes the random bits, applies Kraft's inequality to the resulting binary decision tree
and then Jensen's inequality.  In the tree model `Alg` it is shorter to prove the combined
statement directly by induction on the tree (`Alg.card_mul_logb_le_sum_cost`):

  if the tree outputs `g i` on every run under the answers `f i`, for all `i` in a finite set
  `S` on which `g` is injective, then `∑ i ∈ S, cost (f i) ≥ |S| log₂ |S|`.

* `ret`: the single output is `g i` for every `i ∈ S`, so `|S| ≤ 1`.
* `query`: the set `S` splits into the orders answering *true* and *false*; every order pays one
  comparison, and `a log₂ a + b log₂ b + (a + b) ≥ (a + b) log₂ (a + b)` (`natCast_mul_logb_split`,
  which is the bound `H(p) ≤ 1` on the binary entropy, i.e. the convexity step that replaces
  Kraft + Jensen).
* `rand`: the cost is the average of the costs of the subtrees, and each subtree is correct on all
  of `S`.

The maximum over `S` is at least the average, which gives `lemma_10_1`.
-/

namespace GenSort

open Finset

/-- `(a + b) ln (a + b) ≤ a ln a + b ln b + (a + b) ln 2` for positive reals: the binary entropy is
at most one bit. -/
theorem mul_log_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * Real.log (a + b) ≤ a * Real.log a + b * Real.log b + (a + b) * Real.log 2 := by
  have hab : 0 < a + b := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos (x := 2 * a / (a + b)) (by positivity)
  have h2 := Real.one_sub_inv_le_log_of_pos (x := 2 * b / (a + b)) (by positivity)
  rw [Real.log_div (by positivity) hab.ne', Real.log_mul (by norm_num) ha.ne'] at h1
  rw [Real.log_div (by positivity) hab.ne', Real.log_mul (by norm_num) hb.ne'] at h2
  have e1 : a * (1 - (2 * a / (a + b))⁻¹) = a - (a + b) / 2 := by field_simp
  have e2 : b * (1 - (2 * b / (a + b))⁻¹) = b - (a + b) / 2 := by field_simp
  have h1' := mul_le_mul_of_nonneg_left h1 ha.le
  have h2' := mul_le_mul_of_nonneg_left h2 hb.le
  rw [e1] at h1'
  rw [e2] at h2'
  nlinarith [h1', h2']

/-- The same in base two. -/
theorem mul_logb_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * Real.logb 2 (a + b) ≤ a * Real.logb 2 a + b * Real.logb 2 b + (a + b) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := mul_log_split ha hb
  simp only [Real.logb]
  have e : a * (Real.log a / Real.log 2) + b * (Real.log b / Real.log 2) + (a + b) =
      (a * Real.log a + b * Real.log b + (a + b) * Real.log 2) / Real.log 2 := by
    field_simp
  rw [e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h h2.le

/-- The splitting inequality for cardinalities, with `0 log₂ 0 = 0`. -/
theorem natCast_mul_logb_split (a b : ℕ) :
    ((a + b : ℕ) : ℝ) * Real.logb 2 ((a + b : ℕ) : ℝ) ≤
      (a : ℝ) * Real.logb 2 a + (b : ℝ) * Real.logb 2 b + ((a + b : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  push_cast
  exact mul_logb_split (by exact_mod_cast ha) (by exact_mod_cast hb)

namespace Alg

variable {V α ι : Type}

/-- **Kraft + Jensen, in expectation form.**  If the tree `t` outputs `g i` on every run when the
comparisons are answered by `f i`, for every `i` in a finite set `S` on which `g` is injective,
then the total expected cost over `S` is at least `|S| log₂ |S|`. -/
theorem card_mul_logb_le_sum_cost (f : ι → V → V → Bool) (g : ι → α) (t : Alg V α) :
    ∀ S : Finset ι, Set.InjOn g S → (∀ i ∈ S, ∀ a ∈ t.outs (f i), a = g i) →
      (S.card : ℝ) * Real.logb 2 S.card ≤ ∑ i ∈ S, t.cost (f i) := by
  induction t with
  | ret a =>
    intro S hinj h
    have hS : S.card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
      hinj hi hj ((h i hi a rfl).symm.trans (h j hj a rfl))
    have h01 : S.card = 0 ∨ S.card = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  | query x y k ih =>
    intro S hinj h
    classical
    set S₁ := S.filter fun i => f i x y = true with hS₁
    set S₂ := S.filter fun i => ¬ f i x y = true with hS₂
    have hcard : S₁.card + S₂.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun i => f i x y = true)
    have h₁ := ih true S₁ (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) (by
      intro i hi a ha
      rw [hS₁, Finset.mem_filter] at hi
      refine h i hi.1 a ?_
      simpa [hi.2] using ha)
    have h₂ := ih false S₂ (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) (by
      intro i hi a ha
      rw [hS₂, Finset.mem_filter] at hi
      refine h i hi.1 a ?_
      have hf : f i x y = false := by simpa using hi.2
      simpa [hf] using ha)
    have hsum : ∑ i ∈ S, (query x y k).cost (f i) =
        (S.card : ℝ) + (∑ i ∈ S₁, (k true).cost (f i) + ∑ i ∈ S₂, (k false).cost (f i)) := by
      simp only [cost_query, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i => f i x y = true)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hf : f i x y = false := by simpa using (Finset.mem_filter.1 hi).2
        rw [hf]
    have hsplit := natCast_mul_logb_split S₁.card S₂.card
    rw [hcard] at hsplit
    rw [hsum]
    linarith
  | rand n k ih =>
    intro S hinj h
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hk : ∀ j, (S.card : ℝ) * Real.logb 2 S.card ≤ ∑ i ∈ S, (k j).cost (f i) := fun j =>
      ih j S hinj fun i hi a ha => h i hi a (Set.mem_iUnion.2 ⟨j, ha⟩)
    simp only [cost_rand]
    rw [← Finset.sum_div, le_div_iff₀ hn, Finset.sum_comm]
    calc (S.card : ℝ) * Real.logb 2 S.card * (n + 1)
        = ∑ _j : Fin (n + 1), (S.card : ℝ) * Real.logb 2 S.card := by
          simp [mul_comm]
      _ ≤ ∑ j : Fin (n + 1), ∑ i ∈ S, (k j).cost (f i) := Finset.sum_le_sum fun j _ => hk j

/-- The worst case over a nonempty `S` costs at least `log₂ |S|`. -/
theorem exists_logb_card_le_cost (f : ι → V → V → Bool) (g : ι → α) (t : Alg V α)
    (S : Finset ι) (hS : S.Nonempty) (hinj : Set.InjOn g S)
    (h : ∀ i ∈ S, ∀ a ∈ t.outs (f i), a = g i) :
    ∃ i ∈ S, Real.logb 2 S.card ≤ t.cost (f i) := by
  apply Finset.exists_le_of_sum_le hS
  have := card_mul_logb_le_sum_cost f g t S hinj h
  simpa using this

end Alg

/-- `numHam` as the cardinality of a filter, for any decidability instance. -/
theorem numHam_eq_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidablePred fun π : Equiv.Perm (Fin n) => IsHamOrder G π] :
    numHam G = (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsHamOrder G π).card := by
  unfold numHam
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- **Lemma 10.1.**  Every randomized algorithm that always outputs `π` makes at least
`log₂ h(G)` comparisons in expectation for some Hamiltonian order `π`. -/
theorem lemma_10_1 : Lemma_10_1 := by
  intro n G t ht hpos
  classical
  set S := Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsHamOrder G π with hS
  have hnum : numHam G = S.card := numHam_eq_card G
  have hne : S.Nonempty := Finset.card_pos.1 (hnum ▸ hpos)
  obtain ⟨π, hπ, hle⟩ := Alg.exists_logb_card_le_cost (fun π => ord π) (fun π => π) t S hne
    (fun _ _ _ _ h => h) (fun π hπ a ha => ht π (Finset.mem_filter.1 hπ).2 a ha)
  exact ⟨π, (Finset.mem_filter.1 hπ).2, by rw [hnum]; exact hle⟩

end GenSort
