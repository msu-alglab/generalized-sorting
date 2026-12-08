import GenSort.Repair.Basic

/-!
# Algorithm R on the true order: invariants

Here the comparisons are answered by the hidden order `π`, the prediction is a prediction, and
consecutive vertices of `π` are adjacent.  This file follows the first paragraphs of the proof
of Theorem 8.1:

* `Inv`: `S_u ⊆ T_u ⊆ N_u`; recorded edges are true; all edges between an admitted vertex `a`
  and `N_a` are recorded (so every edge inside `A` is recorded, `Inv.rel_iff`); witnesses
  consist of elements of `S_u`; and `A` is the set `Adm k` of the first `k = |A|` vertices of
  an admission sequence that is defined from `G`, `p`, `π` alone (the ready vertex of least
  identifier is admitted next), so the admissions do not depend on the random orders.
* `exists_ready`: the first vertex of `π` outside `A` is ready.
* `step_cases`: every iteration removes elements that follow `u` from `T_u`, or admits `u` with
  `T_u = S_u`, or stores a witness that consists of elements of `S_u` and is not expired.
* `Inv.remove`, `Inv.admit`, `Inv.store`: the three kinds of iterations keep the invariant.
-/

namespace GenSort

namespace Repair

variable {n : ℕ}

section Truth

variable (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))

/-- `S_u`: the elements of `N_u` that truly precede `u`. -/
noncomputable def Sset (u : Fin n) : Finset (Fin n) := (Nset G p u).filter fun x => π x < π u

variable {G p π} in
theorem mem_Sset {u x : Fin n} : x ∈ Sset G p π u ↔ G.Adj x u ∧ p x u = true ∧ π x < π u := by
  simp [Sset, mem_Nset, and_assoc]

/-- The edges with their true directions. -/
def tE : Fin n → Fin n → Prop := fun a b => G.Adj a b ∧ π a < π b

/-- `x` and `y` are in `A` and equal or joined by a path of true edges inside `A`. -/
def tcmp (A : Finset (Fin n)) : Fin n → Fin n → Prop := cmpOn A (tE G π)

/-- `u ∉ A` is ready if `S_u` is a chain in `A`. -/
def Ready (A : Finset (Fin n)) (u : Fin n) : Prop :=
  u ∉ A ∧ ∀ x ∈ Sset G p π u, ∀ y ∈ Sset G p π u, tcmp G π A x y

open Classical in
/-- The admission sequence: `Adm k` is the set of the first `k` admitted vertices.  The next
vertex admitted is the ready vertex of least identifier. -/
noncomputable def Adm : ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 => if h : ∃ u, Ready G p π (Adm k) u then insert (leastOf _ h) (Adm k) else Adm k

open Classical in
/-- `γ(x, y)`: the number of admissions after which `x` and `y` are first both in `A` and
comparable (`n + 1` if this never happens).  `γ(x, x)` is the admission time of `x`. -/
noncomputable def gam (q : Fin n × Fin n) : ℕ :=
  if h : ∃ k, tcmp G π (Adm G p π k) q.1 q.2 then Nat.find h else n + 1

variable {G π} in
theorem ltOn_tE_lt {A : Finset (Fin n)} {x y : Fin n} (h : ltOn A (tE G π) x y) : π x < π y := by
  induction h with
  | single h => exact h.2.2.2
  | tail _ h ih => exact ih.trans h.2.2.2

variable {G π} in
theorem tcmp_mono {A A' : Finset (Fin n)} (h : A ⊆ A') {x y : Fin n} :
    tcmp G π A x y → tcmp G π A' x y :=
  cmpOn_mono (fun _ _ ha hb he => ⟨h ha, h hb, he⟩) h

theorem Adm_succ_subset (k : ℕ) : Adm G p π k ⊆ Adm G p π (k + 1) := by
  rw [Adm]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact subset_rfl

theorem Adm_mono {j k : ℕ} (h : j ≤ k) : Adm G p π j ⊆ Adm G p π k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (Adm_succ_subset G p π _)

variable {G p π} in
theorem Adm_succ_of_ready {k : ℕ} {u : Fin n} (hu : Ready G p π (Adm G p π k) u)
    (hmin : ∀ v, Ready G p π (Adm G p π k) v → u ≤ v) :
    Adm G p π (k + 1) = insert u (Adm G p π k) := by
  have h : ∃ u, Ready G p π (Adm G p π k) u := ⟨u, hu⟩
  rw [Adm, dite_eq_left h, leastOf_eq _ h hu hmin]

variable {G p π} in
theorem gam_le {k : ℕ} {q : Fin n × Fin n} (h : tcmp G π (Adm G p π k) q.1 q.2) :
    gam G p π q ≤ k := by
  classical
  have hex : ∃ k, tcmp G π (Adm G p π k) q.1 q.2 := ⟨k, h⟩
  rw [gam, dite_eq_left hex]
  exact Nat.find_le h

variable {G p π} in
theorem lt_gam {k : ℕ} {q : Fin n × Fin n} (hk : k ≤ n)
    (h : ¬ tcmp G π (Adm G p π k) q.1 q.2) : k < gam G p π q := by
  classical
  unfold gam
  split_ifs with hex
  · by_contra hle
    push Not at hle
    exact h (tcmp_mono (Adm_mono G p π hle) (Nat.find_spec hex))
  · omega

variable {G π} in
/-- Consecutive vertices of `π` are joined by true edges: if all vertices up to `y` are in `A`,
then a path of true edges inside `A` leads to `y` from every earlier vertex. -/
theorem ltOn_of_closed (hπ : IsHamOrder G π) {A : Finset (Fin n)} {y : Fin n}
    (hA : ∀ z, π z ≤ π y → z ∈ A) :
    ∀ (d : ℕ) (x : Fin n), (π y : ℕ) = (π x : ℕ) + d + 1 → ltOn A (tE G π) x y := by
  intro d
  induction d with
  | zero =>
    intro x hx
    refine Relation.TransGen.single ⟨hA x ?_, hA y le_rfl, hπ x y (by omega), ?_⟩
    · exact Fin.le_def.2 (by omega)
    · exact Fin.lt_def.2 (by omega)
  | succ d ih =>
    intro x hx
    have hlt : (π x : ℕ) + 1 < n := by have := (π y).isLt; omega
    have hπz : ((π (π.symm ⟨(π x : ℕ) + 1, hlt⟩) : Fin n) : ℕ) = (π x : ℕ) + 1 := by simp
    refine Relation.TransGen.head ⟨hA x ?_, hA _ ?_, hπ x _ hπz.symm, ?_⟩ (ih _ (by omega))
    · exact Fin.le_def.2 (by omega)
    · exact Fin.le_def.2 (by omega)
    · exact Fin.lt_def.2 (by omega)

variable {G π} in
/-- The first vertex of `π` outside `A` is ready. -/
theorem exists_ready (hπ : IsHamOrder G π) {A : Finset (Fin n)} (hA : A ≠ Finset.univ) :
    ∃ u, Ready G p π A u := by
  have hne : (Finset.univ \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h => hA (Finset.univ_subset_iff.1 h)
  obtain ⟨u, hu, hmin⟩ := (Finset.univ \ A).exists_min_image (fun v => π v) hne
  have hbelow : ∀ z, π z < π u → z ∈ A := by
    intro z hz
    by_contra hzA
    exact absurd (hmin z (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hzA⟩)) (not_le.2 hz)
  refine ⟨u, (Finset.mem_sdiff.1 hu).2, fun x hx y hy => ?_⟩
  have hx' := (mem_Sset.1 hx).2.2
  have hy' := (mem_Sset.1 hy).2.2
  refine ⟨hbelow x hx', hbelow y hy', ?_⟩
  rcases lt_trichotomy (π x) (π y) with h | h | h
  · right; left
    refine ltOn_of_closed hπ (fun z hz => hbelow z (lt_of_le_of_lt hz hy'))
      ((π y : ℕ) - (π x : ℕ) - 1) x ?_
    have := Fin.lt_def.1 h
    omega
  · left; exact π.injective h
  · right; right
    refine ltOn_of_closed hπ (fun z hz => hbelow z (lt_of_le_of_lt hz hx'))
      ((π x : ℕ) - (π y : ℕ) - 1) y ?_
    have := Fin.lt_def.1 h
    omega

/-- The invariant of Algorithm R on the true order. -/
structure Inv (st : RState n) : Prop where
  S_sub : ∀ u, Sset G p π u ⊆ st.T u
  T_sub : ∀ u, st.T u ⊆ Nset G p u
  R_true : ∀ e ∈ st.R, G.Adj e.1 e.2 ∧ π e.1 < π e.2
  R_before : ∀ a ∈ st.A, ∀ x ∈ Nset G p a, π x < π a → (x, a) ∈ st.R
  R_after : ∀ a ∈ st.A, ∀ x ∈ Nset G p a, π a < π x → (a, x) ∈ st.R
  Q_sub : ∀ u q, st.Q u = some q → q.1 ∈ Sset G p π u ∧ q.2 ∈ Sset G p π u
  A_adm : st.A = Adm G p π st.A.card

theorem inv_init : Inv G p π (init G p) where
  S_sub _ := Finset.filter_subset _ _
  T_sub _ := subset_rfl
  R_true e he := by simp [init] at he
  R_before a ha := by simp [init] at ha
  R_after a ha := by simp [init] at ha
  Q_sub u q h := by simp [init] at h
  A_adm := by simp [init, Adm]

variable {G p π}

/-- Every edge inside `A` is recorded, with its true direction. -/
theorem Inv.rel_iff (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st) {a b : Fin n}
    (ha : a ∈ st.A) (hb : b ∈ st.A) : st.rel a b ↔ tE G π a b := by
  constructor
  · exact fun h => hI.R_true _ h
  · rintro ⟨hadj, hlt⟩
    have h1 := hp a b hadj
    cases hpab : p a b
    · rw [hpab] at h1
      have hpba : p b a = true := by simpa using h1.symm
      exact hI.R_after a ha b (mem_Nset.2 ⟨hadj.symm, hpba⟩) hlt
    · exact hI.R_before b hb a (mem_Nset.2 ⟨hadj, hpab⟩) hlt

/-- Comparability in the state depends only on `A`. -/
theorem Inv.cmp_iff (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st) {x y : Fin n} :
    st.cmp x y ↔ tcmp G π st.A x y := by
  constructor
  · exact cmpOn_mono (fun a b ha hb he => ⟨ha, hb, (hI.rel_iff hp ha hb).1 he⟩) subset_rfl
  · exact cmpOn_mono (fun a b ha hb he => ⟨ha, hb, (hI.rel_iff hp ha hb).2 he⟩) subset_rfl

/-- Recorded paths are true. -/
theorem Inv.lt_lt {st : RState n} (hI : Inv G p π st) {x y : Fin n} (h : st.lt x y) :
    π x < π y :=
  ltOn_tE_lt (ltOn_mono (fun _ _ ha hb he => ⟨ha, hb, hI.R_true _ he⟩) h)

/-- A nonempty chain has a last element. -/
theorem Inv.chain_hasLast {st : RState n} (hI : Inv G p π st) {u y : Fin n} (hc : st.chain u)
    (hy : y ∈ st.T u) : ∃ x, st.HasLast u x := by
  obtain ⟨x, hx, hmax⟩ := (st.T u).exists_max_image (fun v => π v) ⟨y, hy⟩
  refine ⟨x, hx, fun z hz => ?_⟩
  obtain ⟨-, -, h3⟩ := hc z hz x hx
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3
  · exact Or.inr h3
  · exact absurd (hI.lt_lt h3) (not_lt.2 (hmax z hz))

theorem Inv.remove {st : RState n} (hI : Inv G p π st) {u : Fin n} {D : Finset (Fin n)}
    (hD : ∀ z ∈ D, π u < π z) : Inv G p π (st.remove u D) where
  S_sub v := by
    by_cases h : v = u
    · subst h
      rw [RState.remove_T_self]
      intro x hx
      exact Finset.mem_sdiff.2 ⟨hI.S_sub v hx, fun hxD =>
        lt_asymm (hD x hxD) (mem_Sset.1 hx).2.2⟩
    · rw [RState.remove_T_of_ne st D h]; exact hI.S_sub v
  T_sub v := (st.remove_T_subset u v D).trans (hI.T_sub v)
  R_true := hI.R_true
  R_before := hI.R_before
  R_after := hI.R_after
  Q_sub := hI.Q_sub
  A_adm := hI.A_adm

theorem Inv.store {st : RState n} (hI : Inv G p π st) {u : Fin n} {q : Fin n × Fin n}
    (h1 : q.1 ∈ Sset G p π u) (h2 : q.2 ∈ Sset G p π u) : Inv G p π (st.store u q) where
  S_sub := hI.S_sub
  T_sub := hI.T_sub
  R_true := hI.R_true
  R_before := hI.R_before
  R_after := hI.R_after
  Q_sub v q' hq' := by
    by_cases h : v = u
    · subst h
      rw [RState.store_Q_self] at hq'
      cases hq'
      exact ⟨h1, h2⟩
    · rw [RState.store_Q_of_ne st q h] at hq'; exact hI.Q_sub v q' hq'
  A_adm := hI.A_adm

/-- Admitting `u` when `T_u = S_u` is a chain in `A` and `u` has the least identifier among the
vertices outside `A` without an unexpired witness: all edges between `u` and `N_u` are recorded
with their true directions, and `u` is the ready vertex of least identifier. -/
theorem Inv.admit (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st) {u : Fin n}
    (huA : u ∉ st.A) (hmin : ∀ v, v ∉ st.A → ¬ st.active v → u ≤ v) (hch : st.chain u)
    (hTS : st.T u = Sset G p π u) : Inv G p π (st.admit G p u) where
  S_sub := hI.S_sub
  T_sub := hI.T_sub
  R_true e he := by
    rcases (st.mem_admit_R u G p).1 he with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact hI.R_true e h
    · rw [hTS] at h1
      have := mem_Sset.1 h1
      rw [h2]; exact ⟨this.1, this.2.2⟩
    · have hN := mem_Nset.1 h2
      rw [hTS] at h3
      have hnlt : ¬ π e.2 < π u := fun h => h3 (mem_Sset.2 ⟨hN.1, hN.2, h⟩)
      have hlt : π u < π e.2 :=
        lt_of_le_of_ne (not_lt.1 hnlt) fun h => hN.1.ne (π.injective h).symm
      rw [h1]; exact ⟨hN.1.symm, hlt⟩
  R_before a ha x hx hlt := by
    rw [RState.admit_A, Finset.mem_insert] at ha
    rw [RState.mem_admit_R]
    rcases ha with rfl | ha
    · right; left
      exact ⟨by rw [hTS]; exact mem_Sset.2 ⟨(mem_Nset.1 hx).1, (mem_Nset.1 hx).2, hlt⟩, rfl⟩
    · left; exact hI.R_before a ha x hx hlt
  R_after a ha x hx hlt := by
    rw [RState.admit_A, Finset.mem_insert] at ha
    rw [RState.mem_admit_R]
    rcases ha with rfl | ha
    · right; right
      exact ⟨rfl, hx, by rw [hTS]; exact fun h => lt_asymm hlt (mem_Sset.1 h).2.2⟩
    · left; exact hI.R_after a ha x hx hlt
  Q_sub := hI.Q_sub
  A_adm := by
    have hr : Ready G p π st.A u :=
      ⟨huA, fun x hx y hy => (hI.cmp_iff hp).1 (hch x (hTS ▸ hx) y (hTS ▸ hy))⟩
    have hrmin : ∀ v, Ready G p π st.A v → u ≤ v := by
      intro v hv
      refine hmin v hv.1 ?_
      rintro ⟨q, hq, hncmp⟩
      obtain ⟨hq1, hq2⟩ := hI.Q_sub v q hq
      exact hncmp ((hI.cmp_iff hp).2 (hv.2 _ hq1 _ hq2))
    have hA := hI.A_adm
    rw [RState.admit_A, Finset.card_insert_of_notMem huA]
    rw [hA] at hr hrmin
    rw [Adm_succ_of_ready hr hrmin, ← hA]

/-- The three kinds of iterations on the true order: remove elements that follow `u`; admit `u`
(then `T_u = S_u`); or store a witness, which consists of elements of `S_u`, is not expired, and
is first in the random order among the candidates. -/
theorem step_cases {k1 : Fin n → Fin n → ℕ}
    {k2 : Fin n → Fin n × Fin n → ℕ} {st : RState n} {act : Act n} (hI : Inv G p π st)
    (h : plan G p k1 k2 st = some act) :
    (∃ D : Finset (Fin n), D.Nonempty ∧ D ⊆ st.T act.u ∧ (∀ z ∈ D, π act.u < π z) ∧
        act.next st (ord π) = st.remove act.u D) ∨
    (st.chain act.u ∧ st.T act.u = Sset G p π act.u ∧
        act.next st (ord π) = st.admit G p act.u ∧ act.qs.length ≤ 1) ∨
    (∃ q : Fin n × Fin n, act.next st (ord π) = st.store act.u q ∧
        q.1 ∈ Sset G p π act.u ∧ q.2 ∈ Sset G p π act.u ∧ ¬ st.cmp q.1 q.2 ∧
        ((q.1 = q.2 ∧ act.qs.length = 1 ∧
            ∀ x' ∈ st.T act.u, x' ∉ st.A → k1 act.u q.1 ≤ k1 act.u x') ∨
         (q.1 < q.2 ∧ act.qs.length = 2 ∧
            ∀ q' : Fin n × Fin n, q'.1 ∈ st.T act.u → q'.2 ∈ st.T act.u → q'.1 < q'.2 →
              ¬ st.cmp q'.1 q'.2 → k2 act.u q ≤ k2 act.u q'))) := by
  by_cases hh : act.hits (ord π) = []
  · have hkeep : act.next st (ord π) = act.keep := by simp [Act.next, hh]
    have hS : ∀ z ∈ act.qs, z ∈ Sset G p π act.u := by
      intro z hz
      have hzN := mem_Nset.1 (hI.T_sub _ (plan_qs_mem h hz))
      have hnot : ¬ π act.u < π z := by
        intro hlt
        have : z ∈ act.hits (ord π) := by simp [Act.hits, hz, hlt]
        rw [hh] at this
        simp at this
      exact mem_Sset.2 ⟨hzN.1, hzN.2,
        lt_of_le_of_ne (not_lt.1 hnot) fun e => hzN.1.ne (π.injective e)⟩
    obtain ⟨-, -, -, ⟨hc, hqs, hk⟩ | ⟨hc, hqs, hk⟩⟩ := plan_cases h
    · right; left
      refine ⟨hc, ?_, by rw [hkeep, hk], ?_⟩
      · apply Finset.Subset.antisymm _ (hI.S_sub _)
        intro y hy
        rcases st.lastL_cases act.u with ⟨-, h2⟩ | ⟨x, h1, h2⟩
        · exact absurd (hI.chain_hasLast hc hy) h2
        · have hxS : x ∈ Sset G p π act.u := hS x (by rw [hqs, h1]; simp)
          rcases h2.2 y hy with rfl | hlt
          · exact hxS
          · have hyN := mem_Nset.1 (hI.T_sub _ hy)
            exact mem_Sset.2 ⟨hyN.1, hyN.2, (hI.lt_lt hlt).trans (mem_Sset.1 hxS).2.2⟩
      · rcases st.lastL_cases act.u with ⟨h1, -⟩ | ⟨x, h1, -⟩ <;> simp [hqs, h1]
    · right; right
      refine ⟨st.pick k1 k2 act.u, by rw [hkeep, hk], ?_⟩
      rcases st.pick_spec act.u k1 k2 hc with ⟨x, h1, h2, h3, h4⟩ | ⟨x, y, h1, h2, h3, h4, h5, h6⟩
      · have hxS : x ∈ Sset G p π act.u := hS x (by rw [hqs, h1, wl_diag]; simp)
        rw [h1]
        exact ⟨hxS, hxS, fun hcmp => h3 hcmp.1, Or.inl ⟨rfl, by rw [hqs, h1, wl_diag]; rfl, h4⟩⟩
      · have hxS : x ∈ Sset G p π act.u := hS x (by rw [hqs, h1, wl_of_lt h2]; simp)
        have hyS : y ∈ Sset G p π act.u := hS y (by rw [hqs, h1, wl_of_lt h2]; simp)
        rw [h1]
        exact ⟨hxS, hyS, h5, Or.inr ⟨h2, by rw [hqs, h1, wl_of_lt h2]; rfl, h6⟩⟩
  · left
    refine ⟨(act.hits (ord π)).toFinset, (List.toFinset_nonempty_iff _).2 hh, ?_, ?_,
      by simp [Act.next, hh]⟩
    · intro z hz
      rw [List.mem_toFinset] at hz
      exact plan_qs_mem h (List.mem_of_mem_filter hz)
    · intro z hz
      rw [List.mem_toFinset, Act.hits, List.mem_filter] at hz
      exact ord_eq_true.1 hz.2

end Truth

end Repair

end GenSort
