import GenSort.Learner.Lemma32Class

/-!
# Lemma 3.2, parts 0 and 2: treated classes and the two systems (Section 7.1)

* `L32.TreatedFacts`: equation (3) for a treated class, and `T_i.F = F_i`.
* `L32.sysM_WF`, `L32.sysF_WF`: the mark system and the flag system are well formed, for every
  output of the trainings.
* `L32.sysM_ideal_iff`, `L32.sysF_ideal_iff`: in an active class the ideally marked groups are the
  marked left copies, respectively the flagged stars.
* bounds on the numbers of nodes, on the lists, and on the weights of the groups.
-/

namespace GenSort

namespace L32

variable {n : ℕ} {c : Round n} {G : SimpleGraph (Fin n)} {tab : Finset (Cell n) → Table n}
  {P : Equiv.Perm (Fin n)} {outs : Fin c.K → TrainOut n}

/-! ### Treated classes -/

theorem mem_N {T : Table n} {v x : Copy n} :
    x ∈ T.N v ↔ ∃ cell ∈ T.F, T.star cell = v ∧ T.head cell = x := by
  simp [Table.N, and_assoc]

theorem card_N_le (T : Table n) (v : Copy n) : (T.N v).card ≤ T.D :=
  Finset.card_image_le.trans (T.star_card v)

theorem head_fst' {T : Table n} {cell : Cell n} {x : Copy n} (hcell : cell ∈ T.F)
    (h : T.head cell = x) : x.1 = cell.1 := h ▸ T.head_fst cell hcell

theorem star_fst' {T : Table n} {cell : Cell n} {v : Copy n} (hcell : cell ∈ T.F)
    (h : T.star cell = v) : v.1 = cell.2 := h ▸ T.star_fst cell hcell

/-- The facts about a treated class: equation (3) and `T_i.F = F_i`. -/
structure TreatedFacts (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n))
    (i : ℕ) : Prop where
  ne : (c.Fc P i).Nonempty
  F_eq : (c.T tab P i).F = c.Fc P i
  Dstar_le : Dstar ≤ (c.T tab P i).D
  D_le : (c.T tab P i).D ≤ n
  f_le : (c.Fc P i).card ≤ n * (c.T tab P i).D
  nD_le : n * (c.T tab P i).D ≤ 2 * (c.Fc P i).card

theorem treated_facts (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) {i : ℕ}
    (h : c.treated tab P i) : TreatedFacts c tab P i := by
  obtain ⟨hne, hDs⟩ := h
  obtain ⟨hF, hD⟩ := htab (c.Fc P i) hne fun cell hcell => (Round.Fc_spec hInv P i cell hcell).1
  have hF' : (c.T tab P i).F = c.Fc P i := hF
  have hD' : (c.T tab P i).D = ((c.Fc P i).card + n - 1) / n := hD
  have hfpos : 0 < (c.Fc P i).card := hne.card_pos
  have hfn := Round.card_Fc_le c P i
  have hn : 0 < n := by
    obtain ⟨cell, -⟩ := hne
    exact Fin.pos cell.1
  have h1 := le_mul_ceil hn hD'
  have h2 := ceil_facts hn hfpos hfn hD' (two_le_Dstar.trans hDs)
  exact ⟨hne, hF', hDs, h2.2, h1, h2.1⟩

theorem TreatedFacts.f_pos {i : ℕ} (h : TreatedFacts c tab P i) : 0 < (c.Fc P i).card :=
  h.ne.card_pos

theorem TreatedFacts.D_pos {i : ℕ} (_h : TreatedFacts c tab P i) : 0 < (c.T tab P i).D :=
  (c.T tab P i).D_pos

theorem TreatedFacts.n_pos {i : ℕ} (h : TreatedFacts c tab P i) : 0 < n := by
  obtain ⟨cell, -⟩ := h.ne
  exact Fin.pos cell.1

/-- A class that is not treated has at most `D* n` cells. -/
theorem card_Fc_le_of_not_treated (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) {i : ℕ}
    (h : ¬ c.treated tab P i) : (c.Fc P i).card ≤ n * Dstar := by
  by_cases hne : (c.Fc P i).Nonempty
  · obtain ⟨-, hD⟩ := htab (c.Fc P i) hne fun cell hcell => (Round.Fc_spec hInv P i cell hcell).1
    have hD' : (c.T tab P i).D = ((c.Fc P i).card + n - 1) / n := hD
    have hn : 0 < n := by
      obtain ⟨cell, -⟩ := hne
      exact Fin.pos cell.1
    have h1 := le_mul_ceil hn hD'
    have h2 : (c.T tab P i).D ≤ Dstar := by
      by_contra hlt
      exact h ⟨hne, by omega⟩
    exact h1.trans (Nat.mul_le_mul_left n h2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

theorem card_Bc_le (c : Round n) (π P : Equiv.Perm (Fin n)) (i : ℕ) :
    (c.Bc π P i).card ≤ (c.Fc P i).card :=
  Finset.card_filter_le _ _

theorem TreatedFacts.B_eq {i : ℕ} (h : TreatedFacts c tab P i) (π : Equiv.Perm (Fin n)) :
    (c.T tab P i).B (ord π) = c.Bc π P i := by
  unfold Table.B Round.Bc
  rw [h.F_eq]

theorem mB_le (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n)) (i : ℕ) :
    (c.mB tab P i : ℝ) ≤ (c.Fc P i).card * Real.sqrt (c.tR i) / (c.T tab P i).D :=
  Nat.floor_le (by positivity)

theorem lt_mB_add_one (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n))
    (i : ℕ) :
    ((c.Fc P i).card : ℝ) * Real.sqrt (c.tR i) / (c.T tab P i).D < c.mB tab P i + 1 :=
  Nat.lt_floor_add_one _

/-- `m_i ≤ n √t_i`. -/
theorem TreatedFacts.mB_le_n {i : ℕ} (h : TreatedFacts c tab P i) :
    (c.mB tab P i : ℝ) ≤ n * Real.sqrt (c.tR i) :=
  batch_le (Real.sqrt_nonneg _) h.D_pos h.f_le (mB_le c tab P i)

theorem aN_pos (c : Round n) (i : ℕ) : 0 < c.aN i := by
  unfold Round.aN
  positivity

/-! ### Fibers -/

/-- Counting the cells of a set of groups, group by group. -/
theorem sum_fiber_ite {α β : Type} [Fintype β] [DecidableEq β] (F : Finset α) (hd : α → β)
    (p : β → Prop) [DecidablePred p] (a : ℕ) :
    ∑ x : β, (if p x then ((a * (F.filter fun cell => hd cell = x).card : ℕ) : ℝ) else 0)
      = a * ((F.filter fun cell => p (hd cell)).card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := hd) (s := F.filter fun cell => p (hd cell))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hp
  · have : ((F.filter fun cell => p (hd cell)).filter fun cell => hd cell = x)
        = F.filter fun cell => hd cell = x := by
      ext cell
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hp⟩, h2⟩
    rw [this]
  · have : ((F.filter fun cell => p (hd cell)).filter fun cell => hd cell = x) = ∅ := by
      ext cell
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨-, h1⟩ h2
      exact hp (h2 ▸ h1)
    rw [this]
    simp

/-- The fibers of a map partition a finite set. -/
theorem sum_fiber {α β : Type} [Fintype β] [DecidableEq β] (F : Finset α) (hd : α → β) :
    ∑ x : β, (F.filter fun cell => hd cell = x).card = F.card :=
  (Finset.card_eq_sum_card_fiberwise (f := hd) (s := F) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

/-! ### Quantities of a system that the validation scheme controls -/

section VSys

variable {Grp Nd : Type}

open Classical in
/-- The positive cells of class `i` whose group is ideally marked but not marked. -/
noncomputable def missed (sys : VSys n Grp Nd) (o : Fin n → Fin n → Bool) (mk : Grp → Bool)
    (i : Fin sys.K) : Finset (Cell n) :=
  (sys.B o i).filter fun c => sys.ideal o (sys.grp i c) ∧ mk (sys.grp i c) = false

open Classical in
/-- The weight of the marked groups that are not ideally marked. -/
noncomputable def lightWrong [Fintype Grp] (sys : VSys n Grp Nd) (o : Fin n → Fin n → Bool)
    (mk : Grp → Bool) : ℝ :=
  ∑ g, if mk g = true ∧ ¬ sys.ideal o g then (sys.lw g : ℝ) else 0

open Classical in
/-- The weight of the groups with nonempty lists. -/
noncomputable def listWt [Fintype Grp] (sys : VSys n Grp Nd) : ℝ :=
  ∑ g, if (sys.S g).Nonempty then (sys.lw g : ℝ) else 0

theorem lightWrong_nonneg [Fintype Grp] (sys : VSys n Grp Nd) (o : Fin n → Fin n → Bool)
    (mk : Grp → Bool) : 0 ≤ lightWrong sys o mk := by
  unfold lightWrong
  exact Finset.sum_nonneg fun g _ => by split_ifs <;> positivity

/-- Lemma 6.1 in one inequality: the expected weighted number of missed cells plus the expected
weight of the wrongly marked groups. -/
theorem validate_E_le [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
    {validate : VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)} (hv : ValidateSpec validate)
    (sys : VSys n Grp Nd) (h : ℕ) {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj)
    (π : Equiv.Perm (Fin n)) (τ : Fin sys.K → ℝ) (hτ : ∀ i, 0 ≤ τ i) (κ : ℝ) (hκ : 0 ≤ κ) :
    (validate sys h).E (ord π) (fun mk =>
        ∑ i, τ i * ((missed sys (ord π) mk i).card : ℝ) + κ * lightWrong sys (ord π) mk)
      ≤ ∑ i, τ i * ((h + 1) * (sys.F i).card * (sys.U i).card / (sys.m i + 1))
        + κ * (listWt sys / (h + 1)) := by
  rw [Alg.E_add, Alg.E_sum, Alg.E_const_mul]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_left ?_ hκ)
  · rw [Alg.E_const_mul]
    exact mul_le_mul_of_nonneg_left (hv.heavy sys h adj hWF π i) (hτ i)
  · exact hv.light sys h adj hWF π

end VSys

/-! ### The node identifiers -/

theorem nodeKey_injective (c : Round n) : Function.Injective c.nodeKey := by
  have key : ∀ {x x' y y' : ℕ}, y < n → y' < n → x * n + y = x' * n + y' → x = x' ∧ y = y' := by
    intro x x' y y' hy hy' h
    rcases lt_trichotomy x x' with hlt | heq | hgt
    · have h1 : (x + 1) * n ≤ x' * n := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at h1
      omega
    · subst heq
      exact ⟨rfl, by omega⟩
    · have h1 : (x' + 1) * n ≤ x * n := Nat.mul_le_mul_right n hgt
      rw [Nat.succ_mul] at h1
      omega
  rintro ⟨i, a, b⟩ ⟨i', a', b'⟩ h
  simp only [Round.nodeKey] at h
  obtain ⟨h1, h2⟩ := key b.2 b'.2 h
  obtain ⟨h3, h4⟩ := key a.2 a'.2 h1
  have e1 : i = i' := Fin.ext h3
  have e2 : a = a' := Fin.ext h4
  have e3 : b = b' := Fin.ext h2
  subst e1 e2 e3
  rfl

/-! ### The mark system -/

theorem mem_sysM_S {g ν : c.GN} :
    ν ∈ (c.sysM tab P outs).S g ↔
      c.active tab P outs g.1 ∧
        ∃ v ∈ (outs g.1).ret, g.2 ∈ (c.T tab P g.1).N v ∧ ν = (g.1, v) := by
  classical
  simp only [Round.sysM]
  by_cases h : c.active tab P outs g.1
  · rw [ite_eq_left h]
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨v, ⟨hv, hN⟩, rfl⟩; exact ⟨h, v, hv, hN, rfl⟩
    · rintro ⟨-, v, hv, hN, rfl⟩; exact ⟨v, ⟨hv, hN⟩, rfl⟩
  · rw [ite_eq_right h]
    simp [h]

/-- A node of the list of a left copy comes from a cell of the table. -/
theorem sysM_S_cell {g ν : c.GN} (h : ν ∈ (c.sysM tab P outs).S g) :
    c.active tab P outs g.1 ∧ ∃ cell ∈ (c.T tab P g.1).F,
      (c.T tab P g.1).head cell = g.2 ∧ (c.T tab P g.1).star cell = ν.2 ∧
      ν.2 ∈ (outs g.1).ret ∧ ν.1 = g.1 := by
  obtain ⟨hact, v, hv, hN, rfl⟩ := mem_sysM_S.1 h
  obtain ⟨cell, hcell, hstar, hhead⟩ := mem_N.1 hN
  exact ⟨hact, cell, hcell, hhead, hstar, hv, rfl⟩

theorem sysM_S_eq_empty {g : c.GN} (h : ¬ c.active tab P outs g.1) :
    (c.sysM tab P outs).S g = ∅ := by
  ext ν
  simp only [Finset.notMem_empty, iff_false]
  exact fun hν => h (mem_sysM_S.1 hν).1

theorem sysM_m_pos {i : Fin c.K} (h : c.active tab P outs i) :
    (c.sysM tab P outs).m i = c.mB tab P i := by
  classical
  simp [Round.sysM, h]

theorem sysM_m_neg {i : Fin c.K} (h : ¬ c.active tab P outs i) :
    (c.sysM tab P outs).m i = 0 := by
  classical
  simp [Round.sysM, h]

theorem sysM_lw (g : c.GN) : (c.sysM tab P outs).lw g =
    c.aN g.1 * ((c.T tab P g.1).F.filter fun cell => (c.T tab P g.1).head cell = g.2).card := by
  classical
  simp only [Round.sysM]

/-- **The mark system is well formed**, whatever the trainings returned. -/
theorem sysM_WF (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) : (c.sysM tab P outs).WF G.Adj where
  grp_cls := fun _ _ _ => rfl
  F_adj := fun i cell h => (Round.Fc_spec hInv P i cell h).2.1
  S_adj := by
    intro g ν hν
    obtain ⟨hact, cell, hcell, hhead, hstar, -, -⟩ := sysM_S_cell hν
    have hT := treated_facts htab hInv hact.1
    have hc := Round.Fc_spec hInv P g.1 cell (hT.F_eq ▸ hcell)
    have h1 : g.2.1 = cell.1 := head_fst' hcell hhead
    have h2 : ν.2.1 = cell.2 := star_fst' hcell hstar
    show G.Adj g.2.1 ν.2.1 ∧ G.Adj ν.2.1 g.2.1
    rw [h1, h2]
    exact ⟨hc.2.2, hc.2.1⟩
  S_ne := by
    intro g ν hν
    obtain ⟨-, cell, hcell, hhead, hstar, -, -⟩ := sysM_S_cell hν
    have h1 : g.2.1 = cell.1 := head_fst' hcell hhead
    have h2 : ν.2.1 = cell.2 := star_fst' hcell hstar
    show ν.2.1 ≠ g.2.1
    rw [h1, h2]
    exact ((c.T tab P g.1).ne cell hcell).symm
  key_inj := nodeKey_injective c
  lw_pos := by
    intro g hg
    obtain ⟨ν, hν⟩ := hg
    obtain ⟨-, cell, hcell, hhead, -, -, -⟩ := sysM_S_cell hν
    rw [sysM_lw]
    exact Nat.mul_pos (aN_pos c _)
      (Finset.card_pos.2 ⟨cell, Finset.mem_filter.2 ⟨hcell, hhead⟩⟩)

/-- In an active class, the ideally marked groups of `M` are the marked left copies. -/
theorem sysM_ideal_iff (o : Fin n → Fin n → Bool) {i : Fin c.K} (x : Copy n) :
    (c.sysM tab P outs).ideal o (i, x) ↔
      c.active tab P outs i ∧ (c.T tab P i).marked o (outs i).ret x := by
  unfold VSys.ideal Table.marked
  constructor
  · rintro ⟨ν, hν, hpos⟩
    obtain ⟨hact, cell, hcell, hhead, hstar, hret, -⟩ := sysM_S_cell hν
    refine ⟨hact, cell, hcell, hhead, hstar ▸ hret, ?_⟩
    have h1 : x.1 = cell.1 := head_fst' hcell hhead
    have h2 : ν.2.1 = cell.2 := star_fst' hcell hstar
    have h3 : (c.sysM tab P outs).posAt o (i, x) ν = o ν.2.1 x.1 := rfl
    rw [h3, h2, h1] at hpos
    exact hpos
  · rintro ⟨hact, cell, hcell, hhead, hret, hpos⟩
    refine ⟨(i, (c.T tab P i).star cell), mem_sysM_S.2 ⟨hact, _, hret, ?_, rfl⟩, ?_⟩
    · exact mem_N.2 ⟨cell, hcell, rfl, hhead⟩
    · have h1 : x.1 = cell.1 := head_fst' hcell hhead
      have h2 : ((c.T tab P i).star cell).1 = cell.2 := (c.T tab P i).star_fst cell hcell
      show o ((c.T tab P i).star cell).1 x.1 = true
      rw [h1, h2]
      exact hpos

theorem sysM_U_subset [DecidableEq c.GN] (i : Fin c.K) :
    (c.sysM tab P outs).U i ⊆ (outs i).ret.toFinset.image fun v => ((i, v) : c.GN) := by
  intro ν hν
  simp only [VSys.U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hν
  obtain ⟨g, hg, hν⟩ := hν
  obtain ⟨-, v, hv, -, rfl⟩ := mem_sysM_S.1 hν
  have hg' : g.1 = i := hg
  subst hg'
  exact Finset.mem_image.2 ⟨v, List.mem_toFinset.2 hv, rfl⟩

/-- `K_i ≤ ϱ`: the nodes of a class of `M` are its retained stars. -/
theorem card_sysM_U_le [DecidableEq c.GN] (i : Fin c.K) :
    ((c.sysM tab P outs).U i).card ≤ (outs i).ret.length :=
  (Finset.card_le_card (sysM_U_subset i)).trans
    (Finset.card_image_le.trans (List.toFinset_card_le _))

theorem sysM_U_eq_empty [DecidableEq c.GN] {i : Fin c.K} (h : ¬ c.active tab P outs i) :
    (c.sysM tab P outs).U i = ∅ := by
  ext ν
  simp only [VSys.U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro g hg hν
  have hg' : g.1 = i := hg
  exact h (hg' ▸ (mem_sysM_S.1 hν).1)

/-! ### The flag system -/

theorem mem_sysF_S {g ν : c.GN} :
    ν ∈ (c.sysF tab P outs).S g ↔
      c.active tab P outs g.1 ∧
        ∃ x ∈ (c.T tab P g.1).N g.2, (outs g.1).pilots x = true ∧ ν = (g.1, x) := by
  classical
  simp only [Round.sysF]
  by_cases h : c.active tab P outs g.1
  · rw [ite_eq_left h]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hp⟩, rfl⟩; exact ⟨h, x, hx, hp, rfl⟩
    · rintro ⟨-, x, hx, hp, rfl⟩; exact ⟨x, ⟨hx, hp⟩, rfl⟩
  · rw [ite_eq_right h]
    simp [h]

/-- A node of the list of a star comes from a cell of the table. -/
theorem sysF_S_cell {g ν : c.GN} (h : ν ∈ (c.sysF tab P outs).S g) :
    c.active tab P outs g.1 ∧ ∃ cell ∈ (c.T tab P g.1).F,
      (c.T tab P g.1).star cell = g.2 ∧ (c.T tab P g.1).head cell = ν.2 ∧
      (outs g.1).pilots ν.2 = true ∧ ν.1 = g.1 := by
  obtain ⟨hact, x, hN, hp, rfl⟩ := mem_sysF_S.1 h
  obtain ⟨cell, hcell, hstar, hhead⟩ := mem_N.1 hN
  exact ⟨hact, cell, hcell, hstar, hhead, hp, rfl⟩

theorem sysF_S_eq_empty {g : c.GN} (h : ¬ c.active tab P outs g.1) :
    (c.sysF tab P outs).S g = ∅ := by
  ext ν
  simp only [Finset.notMem_empty, iff_false]
  exact fun hν => h (mem_sysF_S.1 hν).1

theorem sysF_m_pos {i : Fin c.K} (h : c.active tab P outs i) :
    (c.sysF tab P outs).m i = c.mB tab P i := by
  classical
  simp [Round.sysF, h]

theorem sysF_m_neg {i : Fin c.K} (h : ¬ c.active tab P outs i) :
    (c.sysF tab P outs).m i = 0 := by
  classical
  simp [Round.sysF, h]

theorem sysF_lw (g : c.GN) : (c.sysF tab P outs).lw g =
    c.aN g.1 * ((c.T tab P g.1).F.filter fun cell => (c.T tab P g.1).star cell = g.2).card := by
  classical
  simp only [Round.sysF]

/-- **The flag system is well formed**, whatever the trainings returned. -/
theorem sysF_WF (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) : (c.sysF tab P outs).WF G.Adj where
  grp_cls := fun _ _ _ => rfl
  F_adj := fun i cell h => (Round.Fc_spec hInv P i cell h).2.1
  S_adj := by
    intro g ν hν
    obtain ⟨hact, cell, hcell, hstar, hhead, -, -⟩ := sysF_S_cell hν
    have hT := treated_facts htab hInv hact.1
    have hc := Round.Fc_spec hInv P g.1 cell (hT.F_eq ▸ hcell)
    have h1 : g.2.1 = cell.2 := star_fst' hcell hstar
    have h2 : ν.2.1 = cell.1 := head_fst' hcell hhead
    show G.Adj g.2.1 ν.2.1 ∧ G.Adj ν.2.1 g.2.1
    rw [h1, h2]
    exact ⟨hc.2.1, hc.2.2⟩
  S_ne := by
    intro g ν hν
    obtain ⟨-, cell, hcell, hstar, hhead, -, -⟩ := sysF_S_cell hν
    have h1 : g.2.1 = cell.2 := star_fst' hcell hstar
    have h2 : ν.2.1 = cell.1 := head_fst' hcell hhead
    show ν.2.1 ≠ g.2.1
    rw [h1, h2]
    exact (c.T tab P g.1).ne cell hcell
  key_inj := nodeKey_injective c
  lw_pos := by
    intro g hg
    obtain ⟨ν, hν⟩ := hg
    obtain ⟨-, cell, hcell, hstar, -, -, -⟩ := sysF_S_cell hν
    rw [sysF_lw]
    exact Nat.mul_pos (aN_pos c _)
      (Finset.card_pos.2 ⟨cell, Finset.mem_filter.2 ⟨hcell, hstar⟩⟩)

/-- In an active class, the ideally marked groups of `F` are the flagged stars. -/
theorem sysF_ideal_iff (o : Fin n → Fin n → Bool) {i : Fin c.K} (v : Copy n) :
    (c.sysF tab P outs).ideal o (i, v) ↔
      c.active tab P outs i ∧ (c.T tab P i).flagged o (outs i).pilots v := by
  unfold VSys.ideal Table.flagged
  constructor
  · rintro ⟨ν, hν, hpos⟩
    obtain ⟨hact, cell, hcell, hstar, hhead, hp, -⟩ := sysF_S_cell hν
    refine ⟨hact, cell, hcell, hstar, hhead ▸ hp, ?_⟩
    have h1 : v.1 = cell.2 := star_fst' hcell hstar
    have h2 : ν.2.1 = cell.1 := head_fst' hcell hhead
    have h3 : (c.sysF tab P outs).posAt o (i, v) ν = o v.1 ν.2.1 := rfl
    rw [h3, h2, h1] at hpos
    exact hpos
  · rintro ⟨hact, cell, hcell, hstar, hp, hpos⟩
    refine ⟨(i, (c.T tab P i).head cell), mem_sysF_S.2 ⟨hact, _, ?_, hp, rfl⟩, ?_⟩
    · exact mem_N.2 ⟨cell, hcell, hstar, rfl⟩
    · have h1 : v.1 = cell.2 := star_fst' hcell hstar
      have h2 : ((c.T tab P i).head cell).1 = cell.1 := (c.T tab P i).head_fst cell hcell
      show o v.1 ((c.T tab P i).head cell).1 = true
      rw [h1, h2]
      exact hpos

theorem sysF_U_subset [DecidableEq c.GN] (i : Fin c.K) :
    (c.sysF tab P outs).U i ⊆
      (((c.T tab P i).F.image (c.T tab P i).head).filter fun x =>
        (outs i).pilots x = true).image fun x => ((i, x) : c.GN) := by
  intro ν hν
  simp only [VSys.U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hν
  obtain ⟨g, hg, hν⟩ := hν
  obtain ⟨-, cell, hcell, -, hhead, hp, hν1⟩ := sysF_S_cell hν
  have hg' : g.1 = i := hg
  subst hg'
  refine Finset.mem_image.2 ⟨ν.2, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨cell, hcell, hhead⟩, hp⟩,
    ?_⟩
  exact Prod.ext hν1.symm rfl

/-- `K_i` is at most the number of pilots of the class. -/
theorem card_sysF_U_le [DecidableEq c.GN] (i : Fin c.K) :
    ((c.sysF tab P outs).U i).card ≤
      (((c.T tab P i).F.image (c.T tab P i).head).filter fun x =>
        (outs i).pilots x = true).card :=
  (Finset.card_le_card (sysF_U_subset i)).trans Finset.card_image_le

theorem sysF_U_eq_empty [DecidableEq c.GN] {i : Fin c.K} (h : ¬ c.active tab P outs i) :
    (c.sysF tab P outs).U i = ∅ := by
  ext ν
  simp only [VSys.U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro g hg hν
  have hg' : g.1 = i := hg
  exact h (hg' ▸ (mem_sysF_S.1 hν).1)

end L32

end GenSort
