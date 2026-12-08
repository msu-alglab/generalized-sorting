import GenSort.Learner.Validate.Defs

/-!
# The validation scheme: simulation lemmas

The expectation, the cost and the legality of the tree `validate sys h` in terms of the pure
functions of `Defs.lean` evaluated at the true answers `o`, and of the distributions of the
draws:

* `validate_E`, `validate_cost`, `validate_legal`.

The answers of `Alg.askSet s` are `Alg.knowS s o`, which agree with `o` on `s`; the lemmas
`*_knowS` show that every pure function only looks at pairs that were asked.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

/-! ### The first node of a list -/

theorem first_mem {dp : Nd → ℕ} {S : Finset Nd} {ν : Nd} (h : sys.first dp S = some ν) :
    ν ∈ S := by
  have h1 : ν ∈ S.toList := List.argmin_mem (f := sys.okey dp) h
  simpa using h1

theorem first_isSome (dp : Nd → ℕ) {S : Finset Nd} (h : S.Nonempty) :
    ∃ ν, sys.first dp S = some ν := by
  cases hf : sys.first dp S with
  | some ν => exact ⟨ν, rfl⟩
  | none =>
    rw [first, List.argmin_eq_none, Finset.toList_eq_nil] at hf
    exact absurd hf h.ne_empty

theorem first_okey_le {dp : Nd → ℕ} {S : Finset Nd} {ν ν' : Nd} (h : sys.first dp S = some ν)
    (h' : ν' ∈ S) : sys.okey dp ν ≤ sys.okey dp ν' :=
  List.le_of_mem_argmin (f := sys.okey dp) (Finset.mem_toList.mpr h') h

/-- The first node has the largest depth of its list. -/
theorem first_depth_le {dp : Nd → ℕ} {S : Finset Nd} {ν ν' : Nd} (h : sys.first dp S = some ν)
    (h' : ν' ∈ S) : dp ν' ≤ dp ν := by
  have h1 := sys.first_okey_le h h'
  rw [okey, okey, Prod.Lex.toLex_le_toLex] at h1
  rcases h1 with h1 | ⟨h1, _⟩
  · exact (OrderDual.toDual_lt_toDual.mp h1).le
  · exact (OrderDual.toDual_inj.mp h1).ge

/-- No node of the list comes strictly before the first one in the depth order. -/
theorem first_not_before {dp : Nd → ℕ} {S : Finset Nd} {ν ν' : Nd}
    (h : sys.first dp S = some ν) (h' : ν' ∈ S) : ¬ sys.before dp ν' ν := by
  have h1 := sys.first_okey_le h h'
  rw [okey, okey, Prod.Lex.toLex_le_toLex] at h1
  unfold before
  rcases h1 with h1 | ⟨h1, h2⟩
  · have := OrderDual.toDual_lt_toDual.mp h1
    omega
  · have := OrderDual.toDual_inj.mp h1
    have h2' : sys.key ν ≤ sys.key ν' := h2
    omega

theorem before_asymm {dp : Nd → ℕ} {ν ν' : Nd} (h : sys.before dp ν ν') :
    ¬ sys.before dp ν' ν := by
  unfold before at h ⊢
  omega

theorem before_of_depth_lt {dp : Nd → ℕ} {ν ν' : Nd} (h : dp ν' < dp ν) : sys.before dp ν ν' :=
  Or.inl h

/-! ### Valid representatives -/

/-- A representative of a group is a node of its list. -/
def RepOK (rep : Grp → Option Nd) : Prop := ∀ g ν, rep g = some ν → ν ∈ sys.S g

theorem repOK_rep1 (a1 a2 : Fin n → Fin n → Bool) (b : sys.Idx → Cell n) :
    sys.RepOK (sys.rep1 a1 a2 b) := fun _ _ h => sys.first_mem h

theorem rep1_isSome (a1 a2 : Fin n → Fin n → Bool) (b : sys.Idx → Cell n) {g : Grp}
    (h : (sys.S g).Nonempty) : ∃ ν, sys.rep1 a1 a2 b g = some ν :=
  sys.first_isSome _ h

/-! ### The pure functions only look at pairs that were asked -/

theorem cellPos_knowS {s : Finset (Fin n × Fin n)} (o : Fin n → Fin n → Bool) {c : Cell n}
    (h : cpair c ∈ s) : cellPos (Alg.knowS s o) c = cellPos o c :=
  Alg.knowS_of_mem o h

theorem posV_knowS {s : Finset (Fin n × Fin n)} (o : Fin n → Fin n → Bool) {v : Fin n} {ν : Nd}
    (h : sys.vpair v ν ∈ s) : sys.posV (Alg.knowS s o) v ν = sys.posV o v ν := by
  rw [posV_eq_vpair, posV_eq_vpair]
  exact Alg.knowS_of_mem o h

theorem mem_cellPairs (c : sys.Idx → Cell n) (x : sys.Idx) : cpair (c x) ∈ sys.cellPairs c :=
  Finset.mem_image_of_mem _ (mem_univ x)

theorem recs_knowS (o : Fin n → Fin n → Bool) (c : sys.Idx → Cell n) :
    sys.recs (Alg.knowS (sys.cellPairs c) o) c = sys.recs o c := by
  unfold recs
  refine Finset.filter_congr fun x _ => ?_
  rw [cellPos_knowS o (sys.mem_cellPairs c x)]

theorem arcsOf_congr {a a' : Fin n → Fin n → Bool} {g : Grp}
    (h : ∀ ν ∈ sys.S g, sys.posV a (sys.own g) ν = sys.posV a' (sys.own g) ν) :
    sys.arcsOf a g = sys.arcsOf a' g := by
  unfold arcsOf
  refine Finset.filter_congr fun e he => ?_
  rw [Finset.mem_product] at he
  rw [h _ he.1, h _ he.2]

theorem A1_knowS (o : Fin n → Fin n → Bool) (b : sys.Idx → Cell n) (i : Fin sys.K) :
    sys.A1 (Alg.knowS (sys.cellPairs b) o)
        (Alg.knowS (sys.listPairs (sys.recs o b) b) o) b i = sys.A1 o o b i := by
  unfold A1
  split_ifs with h
  · refine Finset.biUnion_congr rfl fun k _ => ?_
    unfold recArcs
    rw [cellPos_knowS o (sys.mem_cellPairs b _)]
    split_ifs with hc
    · refine sys.arcsOf_congr fun ν hν => sys.posV_knowS o ?_
      unfold listPairs
      rw [Finset.mem_biUnion]
      exact ⟨⟨⟨i, h⟩, k⟩, by simp [recs, hc], Finset.mem_image_of_mem _ hν⟩
    · rfl
  · rfl

theorem rep1_knowS (o : Fin n → Fin n → Bool) (b : sys.Idx → Cell n) :
    sys.rep1 (Alg.knowS (sys.cellPairs b) o)
        (Alg.knowS (sys.listPairs (sys.recs o b) b) o) b = sys.rep1 o o b := by
  funext g
  unfold rep1
  rw [A1_knowS]

theorem mem_qnodes_left {rep : Grp → Option Nd} {g : Grp} {γ0 : Option Grp} {ν : Nd}
    (h : rep g = some ν) : ν ∈ qnodes rep g γ0 := by
  simp [qnodes, h]

theorem mem_qnodes_right {rep : Grp → Option Nd} {g : Grp} {γ0 : Option Grp} {ν ν' : Nd}
    (h : rep g = some ν) (h' : γ0.bind rep = some ν') : ν' ∈ qnodes rep g γ0 := by
  simp [qnodes, h, h']

theorem pairArc_congr {a a' : Fin n → Fin n → Bool} {rep : Grp → Option Nd} {g : Grp}
    {γ0 : Option Grp}
    (h : ∀ ν ∈ qnodes rep g γ0, sys.posV a (sys.own g) ν = sys.posV a' (sys.own g) ν) :
    sys.pairArc a rep g γ0 = sys.pairArc a' rep g γ0 := by
  unfold pairArc
  refine Finset.filter_congr fun e _ => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [← h _ (mem_qnodes_left h1)]; exact h3,
      by rw [← h _ (mem_qnodes_right h1 h2)]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [h _ (mem_qnodes_left h1)]; exact h3,
      by rw [h _ (mem_qnodes_right h1 h2)]; exact h4⟩

theorem A2_knowS (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd)
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) :
    sys.A2 (Alg.knowS (sys.cellPairs fun x => (z x).1) o)
        (Alg.knowS (sys.repPairs rep (sys.recs o fun x => (z x).1) z) o) rep z
      = sys.A2 o o rep z := by
  unfold A2 clsArcs2
  refine Finset.biUnion_congr rfl fun a _ => Finset.biUnion_congr rfl fun k _ => ?_
  unfold arc2
  rw [cellPos_knowS o (sys.mem_cellPairs (fun x => (z x).1) ⟨a, k⟩)]
  split_ifs with hc
  · refine sys.pairArc_congr fun ν hν => sys.posV_knowS o ?_
    unfold repPairs
    rw [Finset.mem_biUnion]
    exact ⟨⟨a, k⟩, by simp [recs, hc], Finset.mem_image_of_mem _ hν⟩
  · rfl

theorem marked_knowS (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (dp : Nd → ℕ) {h : ℕ}
    (δ : Fin n → Fin h → Option Grp) (g : Grp) :
    sys.marked (Alg.knowS (sys.deployPairs rep δ) o) rep dp δ g ↔ sys.marked o rep dp δ g := by
  have hk : ∀ (j : Fin h) (ν' : Nd), (δ (sys.own g) j).bind rep = some ν' →
      sys.posV (Alg.knowS (sys.deployPairs rep δ) o) (sys.own g) ν' = sys.posV o (sys.own g) ν' := by
    intro j ν' hν'
    refine sys.posV_knowS o ?_
    unfold deployPairs
    rw [Finset.mem_biUnion]
    refine ⟨sys.own g, mem_univ _, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨j, mem_univ _, Finset.mem_image_of_mem _ (by simp [hν'])⟩
  unfold marked
  constructor
  · rintro ⟨ν, h1, h2⟩
    exact ⟨ν, h1, fun j ν' hν' hneg => h2 j ν' hν' (by rw [hk j ν' hν']; exact hneg)⟩
  · rintro ⟨ν, h1, h2⟩
    exact ⟨ν, h1, fun j ν' hν' hneg => h2 j ν' hν' (by rw [← hk j ν' hν']; exact hneg)⟩

theorem mark_knowS (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (dp : Nd → ℕ) {h : ℕ}
    (δ : Fin n → Fin h → Option Grp) :
    sys.mark (Alg.knowS (sys.deployPairs rep δ) o) rep dp δ = sys.mark o rep dp δ := by
  funext g
  unfold mark
  exact decide_eq_decide.mpr (sys.marked_knowS o rep dp δ g)

theorem mark_eq_true {a : Fin n → Fin n → Bool} {rep : Grp → Option Nd} {dp : Nd → ℕ} {h : ℕ}
    {δ : Fin n → Fin h → Option Grp} {g : Grp} :
    sys.mark a rep dp δ g = true ↔ sys.marked a rep dp δ g := by
  unfold mark
  simp

theorem mark_eq_false {a : Fin n → Fin n → Bool} {rep : Grp → Option Nd} {dp : Nd → ℕ} {h : ℕ}
    {δ : Fin n → Fin h → Option Grp} {g : Grp} :
    sys.mark a rep dp δ g = false ↔ ¬ sys.marked a rep dp δ g := by
  unfold mark
  simp

/-! ### The distributions of the draws -/

theorem batchN_toDist : sys.batchN.toDist = sys.batchD := by
  unfold batchN batchD
  rw [NDist.pi_toDist]
  congr 1
  funext x
  exact NDist.uniformOn_toDist _ _

theorem batch2N_toDist : sys.batch2N.toDist = sys.batch2D := by
  unfold batch2N batch2D
  rw [NDist.pi_toDist]
  congr 1
  funext x
  unfold pairN pairD
  rw [NDist.prod_toDist, NDist.pi_toDist]
  congr 1
  exact NDist.uniformOn_toDist _ _

theorem deployN_toDist (h : ℕ) : (sys.deployN h).toDist = sys.deployD h := by
  unfold deployN deployD
  rw [NDist.pi_toDist]
  congr 1
  funext v
  exact NDist.iid_toDist _ _

theorem batchN_supp {b : sys.Idx → Cell n} (h : 0 < sys.batchN.w b) (x : sys.Idx) :
    b x ∈ sys.F x.1.1 :=
  NDist.uniformOn_w_pos (NDist.pi_w_pos h x)

theorem batchD_supp {b : sys.Idx → Cell n} (h : 0 < sys.batchD.w b) (x : sys.Idx) :
    b x ∈ sys.F x.1.1 :=
  Dist.uniformOn_w_pos (Dist.pi_w_pos h x)

theorem peerN_supp {v : Fin n} {g : Grp} (h : 0 < (sys.peerN v).w (some g)) : g ∈ sys.Gv v := by
  by_contra hg
  simp [peerN, hg] at h

theorem pairN_supp {a : sys.NE} {ζ : Cell n × (Fin n → Option Grp)} (h : 0 < (sys.pairN a).w ζ) :
    ζ.1 ∈ sys.F a.1 ∧ ∀ v g, ζ.2 v = some g → g ∈ sys.Gv v := by
  obtain ⟨h1, h2⟩ := NDist.prod_w_pos h
  refine ⟨NDist.uniformOn_w_pos h1, fun v g hg => sys.peerN_supp ?_⟩
  rw [← hg]
  exact NDist.pi_w_pos h2 v

theorem pairD_supp {a : sys.NE} {ζ : Cell n × (Fin n → Option Grp)} (h : 0 < (sys.pairD a).w ζ) :
    ζ.1 ∈ sys.F a.1 :=
  Dist.uniformOn_w_pos (Dist.prod_w_pos h).1

theorem mem_Gv {v : Fin n} {g : Grp} : g ∈ sys.Gv v ↔ sys.own g = v ∧ (sys.S g).Nonempty := by
  simp [Gv]

/-! ### Stage 1 -/

section Stage

variable {α : Type} (o : Fin n → Fin n → Bool)

theorem stage1_bind (k : (Grp → Option Nd) → Alg (Fin n) α) :
    sys.stage1 >>= k = Alg.sample sys.batchN >>= fun b =>
      Alg.askSet (sys.cellPairs b) >>= fun a1 =>
      Alg.askSet (sys.listPairs (sys.recs a1 b) b) >>= fun a2 => k (sys.rep1 a1 a2 b) := by
  simp only [stage1, bind_assoc, pure_bind]

theorem stage1_E_bind (k : (Grp → Option Nd) → Alg (Fin n) α) (g : α → ℝ) :
    (sys.stage1 >>= k).E o g = sys.batchD.E fun b => (k (sys.rep1 o o b)).E o g := by
  rw [stage1_bind, Alg.E_sample_bind, batchN_toDist]
  refine Dist.E_congr _ fun b _ => ?_
  rw [Alg.E_askSet_bind, sys.recs_knowS, Alg.E_askSet_bind, sys.rep1_knowS]

theorem stage1_cost_bind (k : (Grp → Option Nd) → Alg (Fin n) α) :
    (sys.stage1 >>= k).cost o = sys.batchD.E fun b =>
      ((sys.cellPairs b).card : ℝ)
        + (((sys.listPairs (sys.recs o b) b).card : ℝ) + (k (sys.rep1 o o b)).cost o) := by
  rw [stage1_bind, Alg.cost_sample_bind, batchN_toDist]
  refine Dist.E_congr _ fun b _ => ?_
  rw [Alg.cost_askSet_bind, sys.recs_knowS, Alg.cost_askSet_bind, sys.rep1_knowS]

theorem vpair_adj {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) {g : Grp} {ν : Nd}
    (h : ν ∈ sys.S g) : adj (sys.vpair (sys.own g) ν).1 (sys.vpair (sys.own g) ν).2 := by
  unfold vpair
  split_ifs
  · exact (hWF.S_adj g ν h).2
  · exact (hWF.S_adj g ν h).1

theorem stage1_legal_bind {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj)
    {k : (Grp → Option Nd) → Alg (Fin n) α}
    (hk : ∀ rep, sys.RepOK rep → (k rep).Legal adj) : (sys.stage1 >>= k).Legal adj := by
  rw [stage1_bind]
  refine Alg.legal_sample_bind_supp _ fun b hb => ?_
  refine Alg.legal_bind ((Alg.legal_askSet _).2 ?_) fun a1 =>
    Alg.legal_bind ((Alg.legal_askSet _).2 ?_) fun a2 => hk _ (sys.repOK_rep1 a1 a2 b)
  · intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact hWF.F_adj x.1.1 (b x) (sys.batchN_supp hb x)
  · intro p hp
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hx
    exact sys.vpair_adj hWF hν

/-! ### Stage 2 -/

theorem stage2_bind (rep : Grp → Option Nd) (k : (Nd → ℕ) → Alg (Fin n) α) :
    sys.stage2 rep >>= k = Alg.sample sys.batch2N >>= fun z =>
      Alg.askSet (sys.cellPairs fun x => (z x).1) >>= fun a3 =>
      Alg.askSet (sys.repPairs rep (sys.recs a3 fun x => (z x).1) z) >>= fun a4 =>
      k (depth (sys.A2 a3 a4 rep z)) := by
  simp only [stage2, bind_assoc, pure_bind]

theorem stage2_E_bind (rep : Grp → Option Nd) (k : (Nd → ℕ) → Alg (Fin n) α) (g : α → ℝ) :
    (sys.stage2 rep >>= k).E o g
      = sys.batch2D.E fun z => (k (depth (sys.A2 o o rep z))).E o g := by
  rw [stage2_bind, Alg.E_sample_bind, batch2N_toDist]
  refine Dist.E_congr _ fun z _ => ?_
  rw [Alg.E_askSet_bind, sys.recs_knowS, Alg.E_askSet_bind, sys.A2_knowS]

theorem stage2_cost_bind (rep : Grp → Option Nd) (k : (Nd → ℕ) → Alg (Fin n) α) :
    (sys.stage2 rep >>= k).cost o = sys.batch2D.E fun z =>
      ((sys.cellPairs fun x => (z x).1).card : ℝ)
        + (((sys.repPairs rep (sys.recs o fun x => (z x).1) z).card : ℝ)
          + (k (depth (sys.A2 o o rep z))).cost o) := by
  rw [stage2_bind, Alg.cost_sample_bind, batch2N_toDist]
  refine Dist.E_congr _ fun z _ => ?_
  rw [Alg.cost_askSet_bind, sys.recs_knowS, Alg.cost_askSet_bind, sys.A2_knowS]

theorem stage2_legal_bind {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj)
    {rep : Grp → Option Nd} (hrep : sys.RepOK rep) {k : (Nd → ℕ) → Alg (Fin n) α}
    (hk : ∀ dp, (k dp).Legal adj) : (sys.stage2 rep >>= k).Legal adj := by
  rw [stage2_bind]
  refine Alg.legal_sample_bind_supp _ fun z hz => ?_
  have hsupp : ∀ x : sys.Idx, (z x).1 ∈ sys.F x.1.1 ∧ ∀ v g, (z x).2 v = some g → g ∈ sys.Gv v :=
    fun x => sys.pairN_supp (NDist.pi_w_pos hz x)
  refine Alg.legal_bind ((Alg.legal_askSet _).2 ?_) fun a3 =>
    Alg.legal_bind ((Alg.legal_askSet _).2 ?_) fun a4 => hk _
  · intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact hWF.F_adj x.1.1 (z x).1 (hsupp x).1
  · intro p hp
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hx
    -- `ν` is the representative of the group of the cell or of its peer
    cases hr : rep (sys.grp x.1.1 (z x).1) with
    | none => simp [qnodes, hr] at hν
    | some ν0 =>
      simp only [qnodes, hr, Finset.mem_insert, Option.mem_toFinset, Option.mem_def] at hν
      rcases hν with rfl | hν
      · exact sys.vpair_adj hWF (hrep _ _ hr)
      · obtain ⟨g', hg', hν'⟩ := Option.bind_eq_some_iff.mp hν
        have hown := (sys.mem_Gv.mp ((hsupp x).2 _ _ hg')).1
        rw [← hown]
        exact sys.vpair_adj hWF (hrep _ _ hν')

/-! ### Stage 3 -/

theorem stage3_E (rep : Grp → Option Nd) (dp : Nd → ℕ) (h : ℕ) (g : (Grp → Bool) → ℝ) :
    (sys.stage3 rep dp h).E o g = (sys.deployD h).E fun δ => g (sys.mark o rep dp δ) := by
  rw [stage3, Alg.E_sample_bind, deployN_toDist]
  refine Dist.E_congr _ fun δ _ => ?_
  rw [Alg.E_askSet_bind, sys.mark_knowS, Alg.E_pure]

theorem stage3_cost (rep : Grp → Option Nd) (dp : Nd → ℕ) (h : ℕ) :
    (sys.stage3 rep dp h).cost o
      = (sys.deployD h).E fun δ => ((sys.deployPairs rep δ).card : ℝ) := by
  rw [stage3, Alg.cost_sample_bind, deployN_toDist]
  refine Dist.E_congr _ fun δ _ => ?_
  rw [Alg.cost_askSet_bind, Alg.cost_pure, add_zero]

theorem stage3_legal {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj)
    {rep : Grp → Option Nd} (hrep : sys.RepOK rep) (dp : Nd → ℕ) (h : ℕ) :
    (sys.stage3 rep dp h).Legal adj := by
  rw [stage3]
  refine Alg.legal_sample_bind_supp _ fun δ hδ => ?_
  refine Alg.legal_bind ((Alg.legal_askSet _).2 ?_) fun a5 => Alg.legal_pure _ _
  intro p hp
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hj
  rw [Option.mem_toFinset, Option.mem_def] at hν
  obtain ⟨g', hg', hν'⟩ := Option.bind_eq_some_iff.mp hν
  have hpos : 0 < (sys.peerN v).w (some g') := by
    rw [← hg']
    exact NDist.iid_w_pos (NDist.pi_w_pos hδ v) j
  have hown := (sys.mem_Gv.mp (sys.peerN_supp hpos)).1
  rw [← hown]
  exact sys.vpair_adj hWF (hrep _ _ hν')

end Stage

end VSys

/-! ### The whole scheme -/

section Whole

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd) (h : ℕ) (o : Fin n → Fin n → Bool)

/-- The expectation of a function of the marks, as an expectation over the draws of the three
stages of a pure function of the true answers. -/
theorem validate_E (g : (Grp → Bool) → ℝ) :
    (validate sys h).E o g = sys.batchD.E fun b => sys.batch2D.E fun z =>
      (sys.deployD h).E fun δ =>
        g (sys.mark o (sys.rep1 o o b) (depth (sys.A2 o o (sys.rep1 o o b) z)) δ) := by
  rw [validate, sys.stage1_E_bind]
  refine Dist.E_congr _ fun b _ => ?_
  rw [sys.stage2_E_bind]
  refine Dist.E_congr _ fun z _ => ?_
  rw [sys.stage3_E]

/-- The expected number of comparisons, as an expectation over the draws. -/
theorem validate_cost :
    (validate sys h).cost o = sys.batchD.E fun b =>
      ((sys.cellPairs b).card : ℝ) + (((sys.listPairs (sys.recs o b) b).card : ℝ)
        + sys.batch2D.E fun z =>
          ((sys.cellPairs fun x => (z x).1).card : ℝ)
            + (((sys.repPairs (sys.rep1 o o b) (sys.recs o fun x => (z x).1) z).card : ℝ)
              + (sys.deployD h).E fun δ =>
                  ((sys.deployPairs (sys.rep1 o o b) δ).card : ℝ))) := by
  rw [validate, sys.stage1_cost_bind]
  refine Dist.E_congr _ fun b _ => ?_
  rw [sys.stage2_cost_bind]
  congr 2
  refine Dist.E_congr _ fun z _ => ?_
  rw [sys.stage3_cost]

theorem validate_legal {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) :
    (validate sys h).Legal adj := by
  rw [validate]
  exact sys.stage1_legal_bind hWF fun rep hrep =>
    sys.stage2_legal_bind hWF hrep fun dp => sys.stage3_legal hWF hrep dp h

end Whole

end GenSort
