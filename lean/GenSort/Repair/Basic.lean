import GenSort.Repair.Defs

/-!
# Algorithm R: structural facts

Facts about one iteration that hold for every state and every oracle, and the legality of the
comparisons of `repair` (for every `p`, prediction or not).
-/

namespace GenSort

namespace Repair

variable {n : ℕ}

namespace RState

variable (st : RState n) (u v : Fin n) (D : Finset (Fin n)) (q : Fin n × Fin n)

@[simp] theorem remove_A : (st.remove u D).A = st.A := rfl
@[simp] theorem remove_R : (st.remove u D).R = st.R := rfl
@[simp] theorem remove_Q : (st.remove u D).Q = st.Q := rfl
@[simp] theorem remove_cmp : (st.remove u D).cmp = st.cmp := rfl
@[simp] theorem remove_active : (st.remove u D).active = st.active := rfl

@[simp] theorem remove_T_self : (st.remove u D).T u = st.T u \ D := by simp [remove]

theorem remove_T_of_ne {u v : Fin n} (h : v ≠ u) : (st.remove u D).T v = st.T v := by
  simp [remove, h]

theorem remove_T_subset : (st.remove u D).T v ⊆ st.T v := by
  by_cases h : v = u
  · subst h; rw [remove_T_self]; exact Finset.sdiff_subset
  · rw [remove_T_of_ne st D h]

@[simp] theorem store_A : (st.store u q).A = st.A := rfl
@[simp] theorem store_R : (st.store u q).R = st.R := rfl
@[simp] theorem store_T : (st.store u q).T = st.T := rfl
@[simp] theorem store_cmp : (st.store u q).cmp = st.cmp := rfl

@[simp] theorem store_Q_self : (st.store u q).Q u = some q := by simp [store]

theorem store_Q_of_ne {u v : Fin n} (h : v ≠ u) : (st.store u q).Q v = st.Q v := by
  simp [store, h]

variable (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)

@[simp] theorem admit_A : (st.admit G p u).A = insert u st.A := rfl
@[simp] theorem admit_T : (st.admit G p u).T = st.T := rfl
@[simp] theorem admit_Q : (st.admit G p u).Q = st.Q := rfl

theorem mem_admit_R {e : Fin n × Fin n} :
    e ∈ (st.admit G p u).R ↔
      e ∈ st.R ∨ (e.1 ∈ st.T u ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 ∈ Nset G p u ∧ e.2 ∉ st.T u) := by
  obtain ⟨a, b⟩ := e
  simp only [admit, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Finset.mem_sdiff]
  constructor
  · rintro ((h | ⟨x, hx, rfl, rfl⟩) | ⟨x, hx, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hx, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, hx.1, hx.2⟩)
  · rintro (h | ⟨h1, rfl⟩ | ⟨rfl, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, h1, rfl, rfl⟩)
    · exact Or.inr ⟨b, ⟨h1, h2⟩, rfl, rfl⟩

theorem lastL_cases :
    (st.lastL u = [] ∧ ¬ ∃ x, st.HasLast u x) ∨ ∃ x, st.lastL u = [x] ∧ st.HasLast u x := by
  unfold lastL
  split_ifs with h
  · exact Or.inr ⟨h.choose, rfl, h.choose_spec⟩
  · exact Or.inl ⟨rfl, h⟩

/-- If `T_u` is not a chain in `A`, the set `Q` of step R3 is a first element of `T_u \ A`, or
`T_u ⊆ A` and it is a first pair of elements of `T_u` that is not comparable. -/
theorem pick_spec (k1 : Fin n → Fin n → ℕ) (k2 : Fin n → Fin n × Fin n → ℕ)
    (hnc : ¬ st.chain u) :
    (∃ x, st.pick k1 k2 u = (x, x) ∧ x ∈ st.T u ∧ x ∉ st.A ∧
        ∀ x' ∈ st.T u, x' ∉ st.A → k1 u x ≤ k1 u x') ∨
    (∃ x y, st.pick k1 k2 u = (x, y) ∧ x < y ∧ x ∈ st.T u ∧ y ∈ st.T u ∧ ¬ st.cmp x y ∧
        ∀ q' : Fin n × Fin n, q'.1 ∈ st.T u → q'.2 ∈ st.T u → q'.1 < q'.2 →
          ¬ st.cmp q'.1 q'.2 → k2 u (x, y) ≤ k2 u q') := by
  classical
  by_cases hne : (st.T u \ st.A).Nonempty
  · left
    refine ⟨argminOn (k1 u) (st.T u \ st.A) u, by simp [pick, hne], ?_, ?_, ?_⟩
    · exact (Finset.mem_sdiff.1 (argminOn_mem (k1 u) u hne)).1
    · exact (Finset.mem_sdiff.1 (argminOn_mem (k1 u) u hne)).2
    · intro x' hx' hx'A
      exact argminOn_le (k1 u) u (Finset.mem_sdiff.2 ⟨hx', hx'A⟩)
  · right
    have hsub : ∀ x ∈ st.T u, x ∈ st.A := by
      intro x hx
      by_contra hxA
      exact hne ⟨x, Finset.mem_sdiff.2 ⟨hx, hxA⟩⟩
    have hc : (st.cands u).Nonempty := by
      unfold chain at hnc
      push Not at hnc
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      have hne' : x ≠ y := by
        rintro rfl
        exact hxy (cmpOn_self.2 (hsub x hx))
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact ⟨(x, y), by simp [cands, hx, hy, hlt, hxy]⟩
      · exact ⟨(y, x), by
          simp only [cands, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hy, hx⟩, hlt, fun h => hxy (cmpOn_symm h)⟩⟩
    have hpick : st.pick k1 k2 u = argminOn (k2 u) (st.cands u) (u, u) := by simp [pick, hne]
    have hmem := argminOn_mem (k2 u) (u, u) hc
    rw [← hpick] at hmem
    simp only [cands, Finset.mem_filter, Finset.mem_product] at hmem
    refine ⟨(st.pick k1 k2 u).1, (st.pick k1 k2 u).2, rfl, hmem.2.1, hmem.1.1, hmem.1.2,
      hmem.2.2, ?_⟩
    intro q' h1 h2 h3 h4
    have := argminOn_le (k2 u) (u, u) (s := st.cands u) (x := q') (by
      simp only [cands, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1, h2⟩, h3, h4⟩)
    rw [← hpick] at this
    exact this

end RState

theorem wl_diag (x : Fin n) : wl (x, x) = [x] := by simp [wl]

theorem wl_of_lt {x y : Fin n} (h : x < y) : wl (x, y) = [x, y] := by
  simp [wl, h.ne]

section Plan

variable {G : SimpleGraph (Fin n)} {p : Fin n → Fin n → Bool}
  {k1 : Fin n → Fin n → ℕ} {k2 : Fin n → Fin n × Fin n → ℕ}

theorem plan_eq_none {st : RState n} :
    plan G p k1 k2 st = none ↔ ¬ ∃ u, u ∉ st.A ∧ ¬ st.active u := by
  unfold plan
  split_ifs with h1 h2 <;> simp [h1]

/-- The shape of an iteration. -/
theorem plan_cases {st : RState n} {act : Act n} (h : plan G p k1 k2 st = some act) :
    act.u ∉ st.A ∧ ¬ st.active act.u ∧ (∀ v, v ∉ st.A → ¬ st.active v → act.u ≤ v) ∧
    ((st.chain act.u ∧ act.qs = st.lastL act.u ∧ act.keep = st.admit G p act.u) ∨
     (¬ st.chain act.u ∧ act.qs = wl (st.pick k1 k2 act.u) ∧
        act.keep = st.store act.u (st.pick k1 k2 act.u))) := by
  unfold plan at h
  split_ifs at h with h1 h2
  · have := Option.some.inj h
    subst this
    exact ⟨(leastOf_spec _ h1).1, (leastOf_spec _ h1).2,
      fun v hv1 hv2 => leastOf_le _ h1 ⟨hv1, hv2⟩, Or.inl ⟨h2, rfl, rfl⟩⟩
  · have := Option.some.inj h
    subst this
    exact ⟨(leastOf_spec _ h1).1, (leastOf_spec _ h1).2,
      fun v hv1 hv2 => leastOf_le _ h1 ⟨hv1, hv2⟩, Or.inr ⟨h2, rfl, rfl⟩⟩

/-- Only elements of `T_u` are compared with `u`. -/
theorem plan_qs_mem {st : RState n} {act : Act n} (h : plan G p k1 k2 st = some act)
    {z : Fin n} (hz : z ∈ act.qs) : z ∈ st.T act.u := by
  obtain ⟨-, -, -, ⟨hc, hqs, -⟩ | ⟨hc, hqs, -⟩⟩ := plan_cases h
  · rcases st.lastL_cases act.u with ⟨h1, -⟩ | ⟨x, h1, h2⟩
    · rw [hqs, h1] at hz; simp at hz
    · rw [hqs, h1] at hz
      rw [List.mem_singleton.1 hz]; exact h2.1
  · rcases st.pick_spec act.u k1 k2 hc with ⟨x, h1, h2, -⟩ | ⟨x, y, h1, h2, h3, h4, -⟩
    · rw [hqs, h1, wl_diag] at hz
      rw [List.mem_singleton.1 hz]; exact h2
    · rw [hqs, h1, wl_of_lt h2] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact h3
      · exact h4

/-- An iteration makes at most two comparisons. -/
theorem plan_qs_length {st : RState n} {act : Act n} (h : plan G p k1 k2 st = some act) :
    act.qs.length ≤ 2 := by
  obtain ⟨-, -, -, ⟨hc, hqs, -⟩ | ⟨hc, hqs, -⟩⟩ := plan_cases h
  · rcases st.lastL_cases act.u with ⟨h1, -⟩ | ⟨x, h1, h2⟩ <;> simp [hqs, h1]
  · rcases st.pick_spec act.u k1 k2 hc with ⟨x, h1, h2, -⟩ | ⟨x, y, h1, h2, h3, h4, -⟩
    · simp [hqs, h1, wl_diag]
    · simp [hqs, h1, wl_of_lt h2]

theorem plan_keep_T {st : RState n} {act : Act n} (h : plan G p k1 k2 st = some act) :
    act.keep.T = st.T := by
  obtain ⟨-, -, -, ⟨-, -, hk⟩ | ⟨-, -, hk⟩⟩ := plan_cases h <;> rw [hk] <;> rfl

/-- The next state depends only on the answers to the comparisons made. -/
theorem Act.next_know (act : Act n) (st : RState n) (o : Fin n → Fin n → Bool) :
    act.next st (Alg.know (act.qs.map fun z => (act.u, z)) o) = act.next st o := by
  have h : act.hits (Alg.know (act.qs.map fun z => (act.u, z)) o) = act.hits o := by
    unfold Act.hits
    apply List.filter_congr
    intro z hz
    simp [Alg.know, hz]
  simp [Act.next, h]

theorem rstep_none {st : RState n} (h : plan G p k1 k2 st = none) :
    rstep G p k1 k2 st = none := by
  simp [rstep, h]

theorem rstep_some {st : RState n} {act : Act n} (h : plan G p k1 k2 st = some act) :
    rstep G p k1 k2 st = some (act.qs.map fun z => (act.u, z), act.next st) := by
  simp [rstep, h]

theorem run_succ_none (o : Fin n → Fin n → Bool) (k : ℕ) {st : RState n}
    (h : plan G p k1 k2 st = none) : runP (rstep G p k1 k2) o (k + 1) st = st :=
  runP_succ_none _ _ _ (rstep_none h)

theorem run_succ_some (o : Fin n → Fin n → Bool) (k : ℕ) {st : RState n} {act : Act n}
    (h : plan G p k1 k2 st = some act) :
    runP (rstep G p k1 k2) o (k + 1) st = runP (rstep G p k1 k2) o k (act.next st o) := by
  rw [runP_succ_some _ _ _ (rstep_some h), Act.next_know]

theorem cost_succ_none (o : Fin n → Fin n → Bool) (k : ℕ) {st : RState n}
    (h : plan G p k1 k2 st = none) : costP (rstep G p k1 k2) o (k + 1) st = 0 :=
  costP_succ_none _ _ _ (rstep_none h)

theorem cost_succ_some (o : Fin n → Fin n → Bool) (k : ℕ) {st : RState n} {act : Act n}
    (h : plan G p k1 k2 st = some act) :
    costP (rstep G p k1 k2) o (k + 1) st
      = act.qs.length + costP (rstep G p k1 k2) o k (act.next st o) := by
  rw [costP_succ_some _ _ _ (rstep_some h), Act.next_know, List.length_map]

/-- Every comparison of the iterations is between adjacent vertices. -/
theorem legal_run (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)
    (k1 : Fin n → Fin n → ℕ) (k2 : Fin n → Fin n × Fin n → ℕ) (k : ℕ) (st : RState n)
    (hT : ∀ u, st.T u ⊆ Nset G p u) : (runAlg (rstep G p k1 k2) k st).Legal G.Adj := by
  refine legal_runAlg _ (fun st => ∀ u, st.T u ⊆ Nset G p u) ?_ k st hT
  intro s hs l f hlf
  cases hp : plan G p k1 k2 s with
  | none => rw [rstep_none hp] at hlf; cases hlf
  | some act =>
    rw [rstep_some hp] at hlf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlf)
    constructor
    · intro q hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      exact (mem_Nset.1 (hs _ (plan_qs_mem hp hz))).1.symm
    · intro a v
      unfold Act.next
      split_ifs
      · rw [plan_keep_T hp]; exact hs v
      · exact (RState.remove_T_subset _ _ _ _).trans (hs v)

end Plan

end Repair

/-- Algorithm R compares adjacent vertices only, for every `p` (prediction or not) and on every
branch. -/
theorem repair_legal {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) :
    (repair G p).Legal G.Adj := by
  unfold repair
  refine Alg.legal_sample_bind _ fun σ => Alg.legal_sample_bind _ fun τ => Alg.legal_map _ ?_
  exact Repair.legal_run G p _ _ _ _ fun u => subset_rfl

end GenSort
