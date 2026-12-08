import GenSort.Learner.Validate.Sim

/-!
# The validation scheme: marked groups that are not ideally marked (Lemma 6.1 (a), (b))

A marked group that is not ideally marked has a negative representative (`negMarked_of_marked`).
For one owner `v`, with one more independent peer, the weighted probability that a group with a
negative representative is marked is the probability that the extra peer has a negative
representative strictly before those of all `h` deployed peers, which is at most `1 / (h + 1)`
(`light_owner`, from `Dist.iid_unique_min_le`).  Summing over the owners gives `validate_light`.

The statement holds for every oracle and every system; no well-formedness is needed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

/-- The group `g` has a negative representative that comes strictly before the negative
representatives of the peers `e` of its owner. -/
def NegMarked (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (dp : Nd → ℕ) {h : ℕ} (g : Grp)
    (e : Fin h → Option Grp) : Prop :=
  ∃ ν, rep g = some ν ∧ sys.posV o (sys.own g) ν = false ∧
    ∀ (j : Fin h) (ν' : Nd), (e j).bind rep = some ν' → sys.posV o (sys.own g) ν' = false →
      sys.before dp ν ν'

/-- **Lemma 6.1 (a).**  A marked group that is not ideally marked has a negative
representative. -/
theorem negMarked_of_marked {o : Fin n → Fin n → Bool} {rep : Grp → Option Nd}
    (hrep : sys.RepOK rep) {dp : Nd → ℕ} {h : ℕ} {δ : Fin n → Fin h → Option Grp} {g : Grp}
    (hm : sys.marked o rep dp δ g) (hi : ¬ sys.ideal o g) :
    sys.NegMarked o rep dp g (δ (sys.own g)) := by
  obtain ⟨ν, hν, hall⟩ := hm
  refine ⟨ν, hν, ?_, hall⟩
  by_contra hpos
  exact hi ⟨ν, hrep g ν hν, by rw [posAt_eq_posV]; simpa using hpos⟩

/-! ### The distribution of a peer -/

theorem peerN_none (v : Fin n) (hL : 0 < sys.Lv v) : (sys.peerN v).w none = 0 := by
  simp [peerN, hL.ne']

theorem peerN_some (v : Fin n) (g : Grp) :
    (sys.peerN v).w (some g) = if g ∈ sys.Gv v then sys.lw g else 0 := rfl

theorem peerN_total (v : Fin n) (hL : 0 < sys.Lv v) : (sys.peerN v).total = sys.Lv v := by
  unfold NDist.total
  rw [Fintype.sum_option, sys.peerN_none v hL, zero_add]
  simp only [peerN_some]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- The expectation under `μ_v`, when `G_v` has positive weight. -/
theorem peerD_E (v : Fin n) (hL : 0 < sys.Lv v) (f : Option Grp → ℝ) :
    (sys.Lv v : ℝ) * (sys.peerD v).E f = ∑ g ∈ sys.Gv v, (sys.lw g : ℝ) * f (some g) := by
  have hL' : (sys.Lv v : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold peerD Dist.E
  rw [Fintype.sum_option]
  simp only [NDist.toDist_w, sys.peerN_total v hL, sys.peerN_none v hL, Nat.cast_zero, zero_div,
    zero_mul, zero_add]
  rw [Finset.mul_sum]
  have h1 : ∀ g, (sys.Lv v : ℝ) * (((sys.peerN v).w (some g) : ℝ) / (sys.Lv v) * f (some g))
      = if g ∈ sys.Gv v then (sys.lw g : ℝ) * f (some g) else 0 := by
    intro g
    rw [peerN_some]
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### One owner -/

/-- **Lemma 6.1 (b)**, for one owner: the groups with a negative representative that are
marked have expected weight at most `L_v / (h + 1)`. -/
theorem light_owner (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (hrep : sys.RepOK rep)
    (dp : Nd → ℕ) (h : ℕ) (v : Fin n) :
    ∑ g ∈ univ.filter (fun g => sys.own g = v),
        (sys.lw g : ℝ) * ((sys.peerD v).iid h).P (sys.NegMarked o rep dp g)
      ≤ (sys.Lv v : ℝ) / (h + 1) := by
  -- groups without a representative contribute nothing
  have hsub : sys.Gv v ⊆ univ.filter (fun g => sys.own g = v) := by
    intro g hg
    rw [mem_Gv] at hg
    simp [hg.1]
  have hzero : ∀ g ∈ univ.filter (fun g => sys.own g = v), g ∉ sys.Gv v →
      (sys.lw g : ℝ) * ((sys.peerD v).iid h).P (sys.NegMarked o rep dp g) = 0 := by
    intro g hg hgG
    have hown : sys.own g = v := (Finset.mem_filter.mp hg).2
    have hnone : ∀ e : Fin h → Option Grp, ¬ sys.NegMarked o rep dp g e := by
      rintro e ⟨ν, hν, _⟩
      exact hgG (sys.mem_Gv.mpr ⟨hown, ⟨ν, hrep g ν hν⟩⟩)
    rw [Dist.P_congr _ (q := fun _ => False) fun e _ => iff_false_intro (hnone e), Dist.P_false,
      mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  rcases Nat.eq_zero_or_pos (sys.Lv v) with hL | hL
  · -- total weight zero: all weights vanish
    have hlw : ∀ g ∈ sys.Gv v, sys.lw g = 0 := Finset.sum_eq_zero_iff.mp hL
    rw [Finset.sum_eq_zero fun g hg => by rw [hlw g hg]; simp, hL]
    simp
  · -- one more peer `γ`: it is good if its representative is negative, and `R γ γ'` says that
    -- its representative is strictly before that of `γ'`
    have hmin := Dist.iid_unique_min_le (sys.peerD v) h
      (fun γ => ∃ ν, γ.bind rep = some ν ∧ sys.posV o v ν = false)
      (fun γ γ' => ∀ ν ν', γ.bind rep = some ν → γ'.bind rep = some ν' → sys.before dp ν ν')
      (by
        rintro γ γ' ⟨ν, hν, _⟩ ⟨ν', hν', _⟩ h1 h2
        exact sys.before_asymm (h1 ν ν' hν hν') (h2 ν' ν hν' hν))
    have hLr : (0 : ℝ) < sys.Lv v := by exact_mod_cast hL
    have hsum : ∑ g ∈ sys.Gv v,
          (sys.lw g : ℝ) * ((sys.peerD v).iid h).P (sys.NegMarked o rep dp g)
        = (sys.Lv v : ℝ) * (sys.peerD v).E (fun γ => ((sys.peerD v).iid h).P fun e =>
            (∃ ν, γ.bind rep = some ν ∧ sys.posV o v ν = false) ∧
              ∀ j, (∃ ν, (e j).bind rep = some ν ∧ sys.posV o v ν = false) →
                ∀ ν ν', γ.bind rep = some ν → (e j).bind rep = some ν' →
                  sys.before dp ν ν') := by
      rw [sys.peerD_E v hL]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hown := (sys.mem_Gv.mp hg).1
      congr 1
      refine Dist.P_congr _ fun e _ => ?_
      subst hown
      constructor
      · rintro ⟨ν, hν, hneg, hall⟩
        refine ⟨⟨ν, hν, hneg⟩, ?_⟩
        rintro j ⟨ν', hν', hneg'⟩ ν1 ν1' h1 h1'
        have e1 : ν = ν1 := Option.some.inj (hν.symm.trans h1)
        have e2 : ν' = ν1' := Option.some.inj (hν'.symm.trans h1')
        subst e1 e2
        exact hall j ν' hν' hneg'
      · rintro ⟨⟨ν, hν, hneg⟩, hall⟩
        exact ⟨ν, hν, hneg, fun j ν' hν' hneg' => hall j ⟨ν', hν', hneg'⟩ ν ν' hν hν'⟩
    rw [hsum, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hmin hLr.le

/-! ### All owners -/

theorem sum_Lv :
    ∑ v, (sys.Lv v : ℝ) = ∑ g, if (sys.S g).Nonempty then (sys.lw g : ℝ) else 0 := by
  rw [← Finset.sum_fiberwise univ sys.own]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Lv Gv
  push_cast
  rw [← Finset.filter_filter, Finset.sum_filter]

/-- **Lemma 6.1 (a), (b)** for fixed validations: over the deployment, the marked groups that
are not ideally marked have expected weight at most `1 / (h + 1)` of the weight of the groups
with nonempty lists. -/
theorem light_core (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (hrep : sys.RepOK rep)
    (dp : Nd → ℕ) (h : ℕ) :
    ∑ g, (sys.lw g : ℝ)
        * (sys.deployD h).P (fun δ => sys.mark o rep dp δ g = true ∧ ¬ sys.ideal o g)
      ≤ (∑ g, if (sys.S g).Nonempty then (sys.lw g : ℝ) else 0) / (h + 1) := by
  have h1 : ∀ g, (sys.deployD h).P (fun δ => sys.mark o rep dp δ g = true ∧ ¬ sys.ideal o g)
      ≤ ((sys.peerD (sys.own g)).iid h).P (sys.NegMarked o rep dp g) := by
    intro g
    rw [← Dist.pi_P_eval (fun v => (sys.peerD v).iid h) (sys.own g) (sys.NegMarked o rep dp g)]
    exact Dist.P_mono _ fun δ _ hδ =>
      sys.negMarked_of_marked hrep (sys.mark_eq_true.mp hδ.1) hδ.2
  calc ∑ g, (sys.lw g : ℝ)
        * (sys.deployD h).P (fun δ => sys.mark o rep dp δ g = true ∧ ¬ sys.ideal o g)
      ≤ ∑ g, (sys.lw g : ℝ)
          * ((sys.peerD (sys.own g)).iid h).P (sys.NegMarked o rep dp g) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h1 g) (Nat.cast_nonneg _)
    _ = ∑ v, ∑ g ∈ univ.filter (fun g => sys.own g = v),
          (sys.lw g : ℝ) * ((sys.peerD v).iid h).P (sys.NegMarked o rep dp g) := by
        rw [← Finset.sum_fiberwise univ sys.own]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun g hg => ?_
        rw [(Finset.mem_filter.mp hg).2]
    _ ≤ ∑ v, (sys.Lv v : ℝ) / (h + 1) :=
        Finset.sum_le_sum fun v _ => sys.light_owner o rep hrep dp h v
    _ = _ := by rw [← Finset.sum_div, sys.sum_Lv]

end VSys

open Classical in
/-- **Lemma 6.1 (a), (b)**, for every oracle: the marked groups that are not ideally marked have
expected total weight at most `1 / (h + 1)` of the weight of the groups with nonempty lists. -/
theorem validate_light {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd]
    [DecidableEq Nd] (sys : VSys n Grp Nd) (h : ℕ) (o : Fin n → Fin n → Bool) :
    (validate sys h).E o (fun mk =>
        ∑ g, if mk g = true ∧ ¬ sys.ideal o g then (sys.lw g : ℝ) else 0)
      ≤ (∑ g, if (sys.S g).Nonempty then (sys.lw g : ℝ) else 0) / (h + 1) := by
  rw [validate_E]
  refine Dist.E_le_of_forall_le _ fun b _ => Dist.E_le_of_forall_le _ fun z _ => ?_
  rw [Dist.E_sum]
  have h1 : ∀ g, (sys.deployD h).E (fun δ =>
        if sys.mark o (sys.rep1 o o b) (depth (sys.A2 o o (sys.rep1 o o b) z)) δ g = true
            ∧ ¬ sys.ideal o g then (sys.lw g : ℝ) else 0)
      = (sys.lw g : ℝ) * (sys.deployD h).P (fun δ =>
          sys.mark o (sys.rep1 o o b) (depth (sys.A2 o o (sys.rep1 o o b) z)) δ g = true
            ∧ ¬ sys.ideal o g) :=
    fun g => Dist.E_ite_const _ _ _
  rw [Finset.sum_congr rfl fun g _ => h1 g]
  exact sys.light_core o _ (sys.repOK_rep1 o o b) _ h

end GenSort
