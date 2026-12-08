import GenSort.Learner.Validate.Sim

/-!
# The validation scheme: acyclicity, and ideally marked groups with a negative representative

For the hidden order `o = ord π`, the rank `rk π ν` of a node is the position of its vertex in
the order `◁` (`π` or its reverse).  A node is positive at an owner iff its rank is below the
rank of the owner, so every arc of the scheme increases the rank and all graphs are acyclic.

`kind1` is the first half of the proof of Lemma 6.1 (c): the expected number of positive cells of
class `i` whose group is ideally marked but has a negative representative is at most
`f_i K_i / (m_i + 1)`, by `leave_one_out` applied to the first-validation batch of class `i`
together with one more uniform cell.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

/-! ### The rank -/

/-- The position of a vertex in the order `◁`. -/
def rkV (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  if sys.dir then (π v : ℕ) else n - 1 - (π v : ℕ)

/-- The rank of a node: the position of its vertex in the order `◁`. -/
def rk (π : Equiv.Perm (Fin n)) (ν : Nd) : ℕ := sys.rkV π (sys.p ν)

/-- A node is positive at an owner iff its rank is below that of the owner. -/
theorem posV_true_iff (π : Equiv.Perm (Fin n)) (v : Fin n) (ν : Nd) :
    sys.posV (ord π) v ν = true ↔ sys.rk π ν < sys.rkV π v := by
  unfold posV rk rkV
  have h1 := (π v).isLt
  have h2 := (π (sys.p ν)).isLt
  split_ifs
  · rw [ord_eq_true, Fin.lt_def]
  · rw [ord_eq_true, Fin.lt_def]
    omega

theorem posV_false_iff (π : Equiv.Perm (Fin n)) (v : Fin n) (ν : Nd) :
    sys.posV (ord π) v ν = false ↔ sys.rkV π v ≤ sys.rk π ν := by
  rw [← not_lt, ← sys.posV_true_iff π v ν]
  simp

theorem rankInc_empty (r : Nd → ℕ) : RankInc r (∅ : Finset (Nd × Nd)) :=
  fun a ha => absurd ha (Finset.notMem_empty a)

theorem rankInc_arcsOf (π : Equiv.Perm (Fin n)) (g : Grp) :
    RankInc (sys.rk π) (sys.arcsOf (ord π) g) := by
  intro e he
  rw [arcsOf, Finset.mem_filter] at he
  have h1 := (sys.posV_true_iff π _ _).mp he.2.1
  have h2 := (sys.posV_false_iff π _ _).mp he.2.2
  omega

theorem rankInc_recArcs (π : Equiv.Perm (Fin n)) (i : Fin sys.K) (c : Cell n) :
    RankInc (sys.rk π) (sys.recArcs (ord π) (ord π) i c) := by
  unfold recArcs
  split_ifs
  · exact sys.rankInc_arcsOf π _
  · exact rankInc_empty _

theorem rankInc_pairArc (π : Equiv.Perm (Fin n)) (rep : Grp → Option Nd) (g : Grp)
    (γ0 : Option Grp) : RankInc (sys.rk π) (sys.pairArc (ord π) rep g γ0) := by
  intro e he
  rw [pairArc, Finset.mem_filter] at he
  have h1 := (sys.posV_true_iff π _ _).mp he.2.2.2.1
  have h2 := (sys.posV_false_iff π _ _).mp he.2.2.2.2
  omega

theorem rankInc_arc2 (π : Equiv.Perm (Fin n)) (rep : Grp → Option Nd) (i : Fin sys.K)
    (ζ : Cell n × (Fin n → Option Grp)) :
    RankInc (sys.rk π) (sys.arc2 (ord π) (ord π) rep i ζ) := by
  unfold arc2
  split_ifs
  · exact sys.rankInc_pairArc π rep _ _
  · exact rankInc_empty _

theorem rankInc_clsArcs2 (π : Equiv.Perm (Fin n)) (rep : Grp → Option Nd) (i : Fin sys.K)
    {M : ℕ} (e : Fin M → Cell n × (Fin n → Option Grp)) :
    RankInc (sys.rk π) (sys.clsArcs2 (ord π) (ord π) rep i e) :=
  RankInc.biUnion fun k _ => sys.rankInc_arc2 π rep i (e k)

/-! ### The first kind: a negative representative -/

/-- The cell `c` of class `i` is positive, its group is ideally marked, and the first node of
the list of its group in the depth order of `dp` is negative. -/
def Bad1 (o : Fin n → Fin n → Bool) (i : Fin sys.K) (c : Cell n) (dp : Nd → ℕ) : Prop :=
  cellPos o c = true ∧ c ∈ sys.F i ∧ sys.ideal o (sys.grp i c) ∧
    ∃ ν, sys.first dp (sys.S (sys.grp i c)) = some ν ∧
      sys.posV o (sys.own (sys.grp i c)) ν = false

/-- The arcs of a cell in the first validation, as a map defined on all cells: nothing outside
the table of the class. -/
def alpha1 (o : Fin n → Fin n → Bool) (i : Fin sys.K) (c : Cell n) : Finset (Nd × Nd) :=
  if c ∈ sys.F i then sys.recArcs o o i c else ∅

theorem alpha1_ok {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (i : Fin sys.K) (c : Cell n) :
    RankInc (sys.rk π) (sys.alpha1 (ord π) i c) ∧ ∀ a ∈ sys.alpha1 (ord π) i c, a.1 ∈ sys.U i := by
  unfold alpha1
  split_ifs with hc
  · refine ⟨sys.rankInc_recArcs π i c, fun a ha => ?_⟩
    unfold recArcs at ha
    split_ifs at ha with hp
    · rw [arcsOf, Finset.mem_filter, Finset.mem_product] at ha
      unfold U
      rw [Finset.mem_biUnion]
      exact ⟨sys.grp i c, by simp [hWF.grp_cls i c hc], ha.1.1⟩
    · exact absurd ha (Finset.notMem_empty a)
  · exact ⟨rankInc_empty _, fun a ha => absurd ha (Finset.notMem_empty a)⟩

/-- With the arcs of the cell itself in the graph, a positive cell of an ideally marked group
has put all positive nodes of its list above all negative ones, so the first node is positive. -/
theorem bad1_fails {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (i : Fin sys.K) {M : ℕ} (e : Fin (M + 1) → Cell n) (j : Fin (M + 1)) :
    ¬ sys.Bad1 (ord π) i (e j)
      (depth (∅ ∪ univ.biUnion fun k => sys.alpha1 (ord π) i (e k))) := by
  rintro ⟨hpos, hF, ⟨ν0, hν0S, hν0pos⟩, ν, hfirst, hneg⟩
  have hrk : RankInc (sys.rk π) (∅ ∪ univ.biUnion fun k => sys.alpha1 (ord π) i (e k)) :=
    (rankInc_empty _).union (RankInc.biUnion fun k _ => (sys.alpha1_ok hWF π i (e k)).1)
  have harc : (ν0, ν) ∈ (∅ ∪ univ.biUnion fun k => sys.alpha1 (ord π) i (e k) :
      Finset (Nd × Nd)) := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩)
    rw [alpha1, ite_eq_left hF, recArcs, ite_eq_left hpos, arcsOf, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hν0S, sys.first_mem hfirst⟩, hν0pos, hneg⟩
  have h1 := depth_lt_of_arc hrk harc
  have h2 := sys.first_depth_le hfirst hν0S
  omega

/-- **Lemma 6.1 (c), first kind.**  The expected number of positive cells of class `i` whose
group is ideally marked and has a negative representative is at most `f_i K_i / (m_i + 1)`. -/
theorem kind1 {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (i : Fin sys.K) (hne : (sys.F i).Nonempty) :
    ∑ c ∈ sys.F i, sys.batchD.P (fun b =>
        sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i)))
      ≤ (sys.F i).card * (sys.U i).card / (sys.m i + 1) := by
  -- the depths of the graph of class `i`, as a function of the batch of class `i`
  let G : (Fin (sys.m i) → Cell n) → Nd → ℕ := fun e =>
    depth (univ.biUnion fun k => sys.recArcs (ord π) (ord π) i (e k))
  have hA : ∀ b : sys.Idx → Cell n,
      depth (sys.A1 (ord π) (ord π) b i) = G (fun k => b ⟨⟨i, hne⟩, k⟩) := by
    intro b
    simp only [G, A1, dite_eq_left hne]
  have hP : ∀ c, sys.batchD.P (fun b =>
        sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i)))
      = ((Dist.uniformOn (sys.F i) hne).iid (sys.m i)).E
          (fun e => indP (sys.Bad1 (ord π) i c (G e))) := by
    intro c
    have hblock := Dist.pi_sigma_block_E (A := sys.NE) (N := fun a => sys.m a.1) sys.clsD
      ⟨i, hne⟩ (fun e => indP (sys.Bad1 (ord π) i c (G e)))
    rw [Dist.P_eq_E_indP]
    simp only [hA]
    exact hblock
  rw [Finset.sum_congr rfl fun c _ => hP c]
  -- one more uniform cell
  rw [Dist.uniformOn_sum_iid (sys.F i) hne (sys.m i)
    (fun c e => indP (sys.Bad1 (ord π) i c (G e)))]
  -- leave one out
  have hloo := leave_one_out (Dist.uniformOn (sys.F i) hne) (sys.m i) ∅ (sys.alpha1 (ord π) i)
    (sys.U i) (sys.rk π) (rankInc_empty _) (sys.alpha1_ok hWF π i) (sys.Bad1 (ord π) i)
    (fun e j => sys.bad1_fails hWF π i e j)
  have hle : ((Dist.uniformOn (sys.F i) hne).iid (sys.m i + 1)).E
        (fun e => indP (sys.Bad1 (ord π) i (e (Fin.last _)) (G fun k => e k.castSucc)))
      ≤ (sys.U i).card / (sys.m i + 1) := by
    refine le_trans (le_of_eq ?_) hloo
    rw [Dist.P_eq_E_indP]
    refine Dist.E_congr _ fun e he => ?_
    have hF : ∀ k, e k ∈ sys.F i := fun k => Dist.uniformOn_w_pos (Dist.iid_w_pos he k)
    have hG : G (fun k => e k.castSucc) = depth (∅ ∪ univ.biUnion fun k : Fin (sys.m i) =>
        sys.alpha1 (ord π) i (e k.castSucc)) := by
      simp only [G, Finset.empty_union, alpha1, ite_eq_left (hF _)]
    rw [hG]
  calc ((sys.F i).card : ℝ) * ((Dist.uniformOn (sys.F i) hne).iid (sys.m i + 1)).E
          (fun e => indP (sys.Bad1 (ord π) i (e (Fin.last _)) (G fun k => e k.castSucc)))
      ≤ ((sys.F i).card : ℝ) * ((sys.U i).card / (sys.m i + 1)) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = _ := by ring

end VSys

end GenSort
