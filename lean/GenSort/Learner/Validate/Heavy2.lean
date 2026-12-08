import GenSort.Learner.Validate.Heavy1

/-!
# The validation scheme: inversions with a deployed peer (Lemma 6.1 (c), second kind)

Fix the representatives (the first validation) and one of the `h` deployed peers.  `kind2`: the
expected number of positive cells `c` of class `i` such that the representative of the group of
`c` is positive, the representative of the deployed peer of its owner is negative, and the
former does not come strictly before the latter in the depth order `O` of the second validation,
is at most `f_i K_i / (m_i + 1)`.

The proof conditions on the pairs (cell, peers) of the other classes, whose arcs form `H0`
(`VSys.H0`), redraws the pairs of class `i` (`Dist.pi_sigma_resample`), and applies
`leave_one_out` to them together with one more pair: a uniform cell of `F_i` with the deployed
peers, which are distributed as the peers of a batch position.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

/-- A union over a finite type, split at one index. -/
theorem biUnion_univ_split {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (a : ι)
    (f : ι → Finset β) : univ.biUnion f = (univ.erase a).biUnion f ∪ f a := by
  ext x
  simp only [mem_biUnion, mem_union, mem_erase, mem_univ, true_and, and_true]
  constructor
  · rintro ⟨a', hx⟩
    by_cases h : a' = a
    · right
      exact h ▸ hx
    · left
      exact ⟨a', h, hx⟩
  · rintro (⟨a', _, hx⟩ | hx)
    · exact ⟨a', hx⟩
    · exact ⟨a, hx⟩

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

/-- The cell `c` of class `i` is positive, the representative of its group is positive, the
representative of the peer `γ0` is negative, and the former does not come strictly before the
latter in the depth order of `dp`. -/
def Bad2 (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (i : Fin sys.K) (c : Cell n)
    (dp : Nd → ℕ) (γ0 : Option Grp) : Prop :=
  cellPos o c = true ∧ ∃ ν ν', rep (sys.grp i c) = some ν ∧ γ0.bind rep = some ν' ∧
    sys.posV o (sys.own (sys.grp i c)) ν = true ∧
    sys.posV o (sys.own (sys.grp i c)) ν' = false ∧ ¬ sys.before dp ν ν'

/-- The event `Bad2` for a pair (cell of the table of class `i`, peers). -/
def Ev2 (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (i : Fin sys.K)
    (ζ : Cell n × (Fin n → Option Grp)) (dp : Nd → ℕ) : Prop :=
  ζ.1 ∈ sys.F i ∧ sys.Bad2 o rep i ζ.1 dp (ζ.2 (sys.own (sys.grp i ζ.1)))

/-- The arc of a pair in the second validation, as a map defined on all pairs: nothing if the
cell is outside the table of the class. -/
def alpha2 (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (i : Fin sys.K)
    (ζ : Cell n × (Fin n → Option Grp)) : Finset (Nd × Nd) :=
  if ζ.1 ∈ sys.F i then sys.arc2 o o rep i ζ else ∅

theorem rankInc_alpha2 (π : Equiv.Perm (Fin n)) (rep : Grp → Option Nd) (i : Fin sys.K)
    (ζ : Cell n × (Fin n → Option Grp)) :
    RankInc (sys.rk π) (sys.alpha2 (ord π) rep i ζ) := by
  unfold alpha2
  split_ifs
  · exact sys.rankInc_arc2 π rep i ζ
  · exact rankInc_empty _

theorem alpha2_ok {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (rep : Grp → Option Nd) (hrep : sys.RepOK rep) (i : Fin sys.K)
    (ζ : Cell n × (Fin n → Option Grp)) :
    RankInc (sys.rk π) (sys.alpha2 (ord π) rep i ζ) ∧
      ∀ a ∈ sys.alpha2 (ord π) rep i ζ, a.1 ∈ sys.U i := by
  refine ⟨sys.rankInc_alpha2 π rep i ζ, fun a ha => ?_⟩
  unfold alpha2 at ha
  split_ifs at ha with hc
  · unfold arc2 at ha
    split_ifs at ha with hp
    · rw [pairArc, Finset.mem_filter] at ha
      unfold U
      rw [Finset.mem_biUnion]
      exact ⟨sys.grp i ζ.1, by simp [hWF.grp_cls i ζ.1 hc], hrep _ _ ha.2.1⟩
    · exact absurd ha (Finset.notMem_empty a)
  · exact absurd ha (Finset.notMem_empty a)

/-- With the arc of the pair itself in the graph, the two representatives are in order. -/
theorem ev2_fails (π : Equiv.Perm (Fin n)) (rep : Grp → Option Nd) (i : Fin sys.K)
    (H : Finset (Nd × Nd)) (hH : RankInc (sys.rk π) H) {M : ℕ}
    (e : Fin (M + 1) → Cell n × (Fin n → Option Grp)) (j : Fin (M + 1)) :
    ¬ sys.Ev2 (ord π) rep i (e j)
      (depth (H ∪ univ.biUnion fun k => sys.alpha2 (ord π) rep i (e k))) := by
  rintro ⟨hF, hpos, ν, ν', h1, h2, h3, h4, hnb⟩
  have hrk : RankInc (sys.rk π) (H ∪ univ.biUnion fun k => sys.alpha2 (ord π) rep i (e k)) :=
    hH.union (RankInc.biUnion fun k _ => sys.rankInc_alpha2 π rep i (e k))
  have harc : (ν, ν') ∈ (H ∪ univ.biUnion fun k => sys.alpha2 (ord π) rep i (e k) :
      Finset (Nd × Nd)) := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩)
    rw [alpha2, ite_eq_left hF, arc2, ite_eq_left hpos, pairArc, Finset.mem_filter]
    exact ⟨mem_univ _, h1, h2, h3, h4⟩
  exact hnb (sys.before_of_depth_lt (depth_lt_of_arc hrk harc))

/-! ### Conditioning on the other classes -/

/-- The arcs of the second validation contributed by the classes other than `a`. -/
def H0 (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (a : sys.NE)
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) : Finset (Nd × Nd) :=
  (univ.erase a).biUnion fun a' : sys.NE => sys.clsArcs2 o o rep a'.1 fun k => z ⟨a', k⟩

theorem rankInc_H0 (π : Equiv.Perm (Fin n)) (rep : Grp → Option Nd) (a : sys.NE)
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) :
    RankInc (sys.rk π) (sys.H0 (ord π) rep a z) :=
  RankInc.biUnion fun a' _ => sys.rankInc_clsArcs2 π rep a'.1 _

/-- The graph of the second validation after the pairs of the class `a` have been redrawn. -/
theorem A2_overwrite (o : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (a : sys.NE)
    (e : Fin (sys.m a.1) → Cell n × (Fin n → Option Grp))
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) :
    sys.A2 o o rep (Dist.overwrite (N := fun a : sys.NE => sys.m a.1) a e z)
      = sys.H0 o rep a z ∪ sys.clsArcs2 o o rep a.1 e := by
  unfold A2 H0
  rw [biUnion_univ_split a]
  congr 1
  · refine Finset.biUnion_congr rfl fun a' ha' => ?_
    simp only [Dist.overwrite_ne a e z (Finset.ne_of_mem_erase ha')]
  · simp only [Dist.overwrite_same]

/-- A deployed peer of an owner is distributed as the peer of that owner at a batch position of
the second validation. -/
theorem deploy_P_eval (h : ℕ) (v : Fin n) (j : Fin h) (Ψ : Option Grp → Prop) :
    (sys.deployD h).P (fun δ => Ψ (δ v j)) = (Dist.pi sys.peerD).P (fun γ => Ψ (γ v)) := by
  unfold deployD
  rw [Dist.pi_P_eval (fun v => (sys.peerD v).iid h) v (fun e => Ψ (e j)),
    Dist.pi_P_eval sys.peerD v Ψ]
  exact Dist.pi_P_eval (fun _ => sys.peerD v) j Ψ

/-! ### The second kind -/

/-- The bound of `leave_one_out` for the pairs of class `i`, given the arcs `H` of the other
classes. -/
theorem kind2_loo {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (i : Fin sys.K) (hne : (sys.F i).Nonempty) (rep : Grp → Option Nd) (hrep : sys.RepOK rep)
    (H : Finset (Nd × Nd)) (hH : RankInc (sys.rk π) H) :
    (((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)).iid (sys.m i + 1)).E
        (fun e => indP (sys.Ev2 (ord π) rep i (e (Fin.last _))
          (depth (H ∪ sys.clsArcs2 (ord π) (ord π) rep i fun k => e k.castSucc))))
      ≤ (sys.U i).card / (sys.m i + 1) := by
  have hloo := leave_one_out ((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)) (sys.m i)
    H (sys.alpha2 (ord π) rep i) (sys.U i) (sys.rk π) hH (sys.alpha2_ok hWF π rep hrep i)
    (sys.Ev2 (ord π) rep i) (fun e j => sys.ev2_fails π rep i H hH e j)
  refine le_trans (le_of_eq ?_) hloo
  rw [Dist.P_eq_E_indP]
  refine Dist.E_congr _ fun e he => ?_
  have hF : ∀ k, (e k).1 ∈ sys.F i := fun k =>
    Dist.uniformOn_w_pos (Dist.prod_w_pos (Dist.iid_w_pos he k)).1
  have hG : sys.clsArcs2 (ord π) (ord π) rep i (fun k => e k.castSucc)
      = univ.biUnion fun k : Fin (sys.m i) => sys.alpha2 (ord π) rep i (e k.castSucc) := by
    simp only [clsArcs2, alpha2, ite_eq_left (hF _)]
  rw [hG]

/-- **Lemma 6.1 (c), second kind**, for one deployed peer `j` and fixed representatives: the
expected number of positive cells of class `i` whose group has a positive representative that
is inverted with the negative representative of the `j`-th peer of its owner is at most
`f_i K_i / (m_i + 1)`. -/
theorem kind2 {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (i : Fin sys.K) (hne : (sys.F i).Nonempty) (rep : Grp → Option Nd) (hrep : sys.RepOK rep)
    (h : ℕ) (j : Fin h) :
    ∑ c ∈ sys.F i, sys.batch2D.E (fun z => (sys.deployD h).P (fun δ =>
        sys.Bad2 (ord π) rep i c (depth (sys.A2 (ord π) (ord π) rep z))
          (δ (sys.own (sys.grp i c)) j)))
      ≤ (sys.F i).card * (sys.U i).card / (sys.m i + 1) := by
  -- the depths after the pairs of class `i` have been redrawn
  let G : (sys.Idx → Cell n × (Fin n → Option Grp)) →
      (Fin (sys.m i) → Cell n × (Fin n → Option Grp)) → Nd → ℕ := fun z e =>
    depth (sys.H0 (ord π) rep ⟨i, hne⟩ z ∪ sys.clsArcs2 (ord π) (ord π) rep i e)
  -- step 1: the deployed peer is a fresh peer, and the pairs of class `i` are redrawn
  have h1 : ∀ c, sys.batch2D.E (fun z => (sys.deployD h).P (fun δ =>
        sys.Bad2 (ord π) rep i c (depth (sys.A2 (ord π) (ord π) rep z))
          (δ (sys.own (sys.grp i c)) j)))
      = sys.batch2D.E (fun z =>
          (((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)).iid (sys.m i)).E (fun e =>
            (Dist.pi sys.peerD).E (fun γ =>
              indP (sys.Bad2 (ord π) rep i c (G z e) (γ (sys.own (sys.grp i c))))))) := by
    intro c
    have hres := Dist.pi_sigma_resample (A := sys.NE) (N := fun a => sys.m a.1) sys.pairD
      ⟨i, hne⟩ (fun z => (sys.deployD h).P (fun δ =>
        sys.Bad2 (ord π) rep i c (depth (sys.A2 (ord π) (ord π) rep z))
          (δ (sys.own (sys.grp i c)) j)))
    refine hres.trans ?_
    refine Dist.E_congr _ fun z _ => Dist.E_congr _ fun e _ => ?_
    rw [sys.A2_overwrite (ord π) rep ⟨i, hne⟩ e z,
      sys.deploy_P_eval h (sys.own (sys.grp i c)) j
        (fun γ0 => sys.Bad2 (ord π) rep i c _ γ0), Dist.P_eq_E_indP]
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Dist.E_sum]
  -- step 2: for all pairs of the other classes, leave one out
  have h2 : ∀ z, ∑ c ∈ sys.F i,
        (((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)).iid (sys.m i)).E (fun e =>
          (Dist.pi sys.peerD).E (fun γ =>
            indP (sys.Bad2 (ord π) rep i c (G z e) (γ (sys.own (sys.grp i c))))))
      ≤ (sys.F i).card * ((sys.U i).card / (sys.m i + 1)) := by
    intro z
    have h3 : ∑ c ∈ sys.F i,
          (((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)).iid (sys.m i)).E (fun e =>
            (Dist.pi sys.peerD).E (fun γ =>
              indP (sys.Bad2 (ord π) rep i c (G z e) (γ (sys.own (sys.grp i c))))))
        = ∑ c ∈ sys.F i,
          (((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)).iid (sys.m i)).E (fun e =>
            (Dist.pi sys.peerD).E (fun γ => indP (sys.Ev2 (ord π) rep i (c, γ) (G z e)))) := by
      refine Finset.sum_congr rfl fun c hc => Dist.E_congr _ fun e _ => Dist.E_congr _ fun γ _ => ?_
      exact indP_congr ⟨fun hb => ⟨hc, hb⟩, fun hb => hb.2⟩
    rw [h3, Dist.uniformOn_prod_sum_iid (sys.F i) hne (Dist.pi sys.peerD) (sys.m i)
      (fun ζ e => indP (sys.Ev2 (ord π) rep i ζ (G z e)))]
    exact mul_le_mul_of_nonneg_left
      (sys.kind2_loo hWF π i hne rep hrep _ (sys.rankInc_H0 π rep ⟨i, hne⟩ z)) (Nat.cast_nonneg _)
  calc sys.batch2D.E (fun z => ∑ c ∈ sys.F i,
        (((Dist.uniformOn (sys.F i) hne).prod (Dist.pi sys.peerD)).iid (sys.m i)).E (fun e =>
          (Dist.pi sys.peerD).E (fun γ =>
            indP (sys.Bad2 (ord π) rep i c (G z e) (γ (sys.own (sys.grp i c)))))))
      ≤ sys.batch2D.E (fun _ => ((sys.F i).card : ℝ) * ((sys.U i).card / (sys.m i + 1))) :=
        Dist.E_mono' _ h2
    _ = _ := by rw [Dist.E_const]; ring

end VSys

end GenSort
