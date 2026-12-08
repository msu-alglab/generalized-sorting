import GenSort.Learner.Validate.Sim

/-!
# The validation scheme: the number of comparisons (Lemma 6.2)

`validate_cost_le`: two batches per class, at most two more comparisons per position of the
second batch, at most `h` per owner in the deployment, and the lists of the groups of the
records of the first validation.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

theorem card_Idx : Fintype.card sys.Idx = ∑ a : sys.NE, sys.m a.1 := by
  rw [Fintype.card_sigma]
  simp

/-- A sum over the classes with a nonempty table is at most the sum over all classes. -/
theorem sum_NE_le (f : Fin sys.K → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ a : sys.NE, f a.1 ≤ ∑ i, f i := by
  rw [← Finset.sum_subtype (univ.filter fun i => (sys.F i).Nonempty) (by simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

theorem card_Idx_le : (Fintype.card sys.Idx : ℝ) ≤ ∑ i, (sys.m i : ℝ) := by
  rw [card_Idx]
  push_cast
  exact sys.sum_NE_le (fun i => (sys.m i : ℝ)) fun i => Nat.cast_nonneg _

theorem card_cellPairs_le (c : sys.Idx → Cell n) :
    ((sys.cellPairs c).card : ℝ) ≤ ∑ i, (sys.m i : ℝ) := by
  refine le_trans ?_ sys.card_Idx_le
  have h : (sys.cellPairs c).card ≤ Fintype.card sys.Idx :=
    Finset.card_image_le.trans (by simp)
  exact_mod_cast h

theorem card_qnodes_le (rep : Grp → Option Nd) (g : Grp) (γ0 : Option Grp) :
    (qnodes rep g γ0).card ≤ 2 := by
  unfold qnodes
  cases rep g with
  | none => simp
  | some ν =>
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Option.card_toFinset]
    cases γ0.bind rep <;> simp

theorem card_repPairs_le (rep : Grp → Option Nd) (R : Finset sys.Idx)
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) :
    ((sys.repPairs rep R z).card : ℝ) ≤ 2 * ∑ i, (sys.m i : ℝ) := by
  have h1 : (sys.repPairs rep R z).card ≤ 2 * Fintype.card sys.Idx := by
    unfold repPairs
    refine Finset.card_biUnion_le.trans ?_
    have h2 : ∀ x ∈ R, ((qnodes rep (sys.grp x.1.1 (z x).1)
        ((z x).2 (sys.own (sys.grp x.1.1 (z x).1)))).image
          (sys.vpair (sys.own (sys.grp x.1.1 (z x).1)))).card ≤ 2 :=
      fun x _ => Finset.card_image_le.trans (card_qnodes_le _ _ _)
    refine (Finset.sum_le_sum h2).trans ?_
    have h3 := Finset.card_le_univ R
    simp only [Finset.sum_const, smul_eq_mul]
    omega
  calc ((sys.repPairs rep R z).card : ℝ) ≤ 2 * (Fintype.card sys.Idx : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by have := sys.card_Idx_le; linarith

theorem card_deployPairs_le (rep : Grp → Option Nd) {h : ℕ} (δ : Fin n → Fin h → Option Grp) :
    ((sys.deployPairs rep δ).card : ℝ) ≤ h * n := by
  have h1 : (sys.deployPairs rep δ).card ≤ n * h := by
    unfold deployPairs
    refine Finset.card_biUnion_le.trans ?_
    have h2 : ∀ v ∈ (univ : Finset (Fin n)),
        (univ.biUnion fun j => ((δ v j).bind rep).toFinset.image (sys.vpair v)).card ≤ h := by
      intro v _
      refine Finset.card_biUnion_le.trans ?_
      have h3 : ∀ j ∈ (univ : Finset (Fin h)),
          (((δ v j).bind rep).toFinset.image (sys.vpair v)).card ≤ 1 := by
        intro j _
        refine Finset.card_image_le.trans ?_
        rw [Option.card_toFinset]
        cases (δ v j).bind rep <;> simp
      refine (Finset.sum_le_sum h3).trans ?_
      simp
    refine (Finset.sum_le_sum h2).trans ?_
    simp
  have h4 : ((sys.deployPairs rep δ).card : ℝ) ≤ ((n * h : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h4
  linarith

/-- Reading the lists costs at most `∑_i (m_i / f_i) ∑_{c ∈ F_i} |S_{g(c)}|` in expectation. -/
theorem E_card_listPairs_le (o : Fin n → Fin n → Bool) :
    sys.batchD.E (fun b => ((sys.listPairs (sys.recs o b) b).card : ℝ))
      ≤ ∑ i, (sys.m i : ℝ) / (sys.F i).card
          * ∑ c ∈ sys.F i, ((sys.S (sys.grp i c)).card : ℝ) := by
  -- every position reads at most the list of the group of its cell
  have h1 : ∀ b : sys.Idx → Cell n, ((sys.listPairs (sys.recs o b) b).card : ℝ)
      ≤ ∑ x : sys.Idx, ((sys.S (sys.grp x.1.1 (b x))).card : ℝ) := by
    intro b
    have h : (sys.listPairs (sys.recs o b) b).card
        ≤ ∑ x : sys.Idx, (sys.S (sys.grp x.1.1 (b x))).card := by
      unfold listPairs
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun x _ => Finset.card_image_le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact_mod_cast h
  refine (sys.batchD.E_mono' h1).trans ?_
  rw [Dist.E_sum]
  have h2 : ∀ x : sys.Idx,
      sys.batchD.E (fun b => ((sys.S (sys.grp x.1.1 (b x))).card : ℝ))
        = (∑ c ∈ sys.F x.1.1, ((sys.S (sys.grp x.1.1 c)).card : ℝ)) / (sys.F x.1.1).card := by
    intro x
    unfold batchD
    rw [Dist.pi_E_eval (fun x : sys.Idx => sys.clsD x.1) x
      (fun c => ((sys.S (sys.grp x.1.1 c)).card : ℝ))]
    unfold clsD
    rw [Dist.uniformOn_E]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (sys.sum_NE_le (fun i => (sys.m i : ℝ) / (sys.F i).card
    * ∑ c ∈ sys.F i, ((sys.S (sys.grp i c)).card : ℝ)) fun i => by positivity)
  exact Finset.sum_congr rfl fun a _ => by ring

end VSys

/-- **Lemma 6.2**, for every oracle. -/
theorem validate_cost_le {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd]
    [DecidableEq Nd] (sys : VSys n Grp Nd) (h : ℕ) (o : Fin n → Fin n → Bool) :
    (validate sys h).cost o
      ≤ 4 * ∑ i, (sys.m i : ℝ) + h * n
        + ∑ i, (sys.m i : ℝ) / (sys.F i).card
            * ∑ c ∈ sys.F i, ((sys.S (sys.grp i c)).card : ℝ) := by
  rw [validate_cost]
  set M : ℝ := ∑ i, (sys.m i : ℝ) with hM
  have hin : ∀ b : sys.Idx → Cell n, (sys.batch2D.E fun z =>
      ((sys.cellPairs fun x => (z x).1).card : ℝ)
        + (((sys.repPairs (sys.rep1 o o b) (sys.recs o fun x => (z x).1) z).card : ℝ)
          + (sys.deployD h).E fun δ => ((sys.deployPairs (sys.rep1 o o b) δ).card : ℝ)))
      ≤ M + (2 * M + h * n) := by
    intro b
    refine Dist.E_le_of_forall_le _ fun z _ => ?_
    refine add_le_add (sys.card_cellPairs_le _) (add_le_add (sys.card_repPairs_le _ _ _) ?_)
    exact Dist.E_le_of_forall_le _ fun δ _ => sys.card_deployPairs_le _ δ
  have hsplit : sys.batchD.E (fun b => (4 * M + h * n)
        + ((sys.listPairs (sys.recs o b) b).card : ℝ))
      = (4 * M + h * n) + sys.batchD.E (fun b => ((sys.listPairs (sys.recs o b) b).card : ℝ)) := by
    rw [Dist.E_add, Dist.E_const]
  have hlist := sys.E_card_listPairs_le o
  calc _ ≤ sys.batchD.E (fun b => (4 * M + h * n)
        + ((sys.listPairs (sys.recs o b) b).card : ℝ)) := by
        refine Dist.E_mono' _ fun b => ?_
        have h1 := sys.card_cellPairs_le b
        have h2 := hin b
        linarith
    _ ≤ _ := by rw [hsplit]; linarith

end GenSort
