import GenSort.Repair.Invariant

/-!
# Algorithm R on the true order: termination, correctness, counting

The second half of the proof of Theorem 8.1, for fixed random orders (keys `k1`, `k2`).

* `potential` decreases in every iteration, so the run stops within `fuel` iterations, and it
  stops only when `A = V` (`run_true`, `final_A`).
* At the end all edges are recorded with their true directions and the only compatible order is
  `π` (`output_eq`).
* Counting.  `budget` is an amortized bound for the number of comparisons still to be made:
  twice the number of wrong elements still in the sets `T_u`, plus the number of vertices not
  yet admitted, plus the number of singleton witnesses and twice the number of pair witnesses
  that can still be stored.  A witness `{x}` of `u` can be stored only if the admission time of
  `x` is a strict record along the order of `N_u` restricted to `S_u`, and a witness `{x, y}`
  only if `γ(x, y)` is a strict record along the order of the pairs of `S_u`; and each is stored
  at most once.  Every iteration pays for its comparisons by a decrease of the budget
  (`step_true`), so the run makes at most `2w + n + ∑_u (r1_u + 2 r2_u)` comparisons, where
  `r1_u` and `r2_u` are the numbers of strict records (`det_spec`).
-/

namespace GenSort

namespace Repair

variable {n : ℕ}

theorem sum_add_one_le {f g : Fin n → ℕ} (u : Fin n) (h : ∀ v, f v ≤ g v)
    (hu : f u + 1 ≤ g u) : ∑ v, f v + 1 ≤ ∑ v, g v := by
  have := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h i) ⟨u, Finset.mem_univ _, hu⟩
  omega

/-! ### Witnesses that can still be stored -/

section Avail

variable {β : Type}

open Classical in
/-- The elements `b` of `W` whose witness `ι b` is not expired and is not the current witness of
`u`. -/
noncomputable def avail (W : Finset β) (ι : β → Fin n × Fin n) (st : RState n) (u : Fin n) :
    Finset β :=
  W.filter fun b => ¬ st.cmp (ι b).1 (ι b).2 ∧ st.Q u ≠ some (ι b)

theorem avail_subset (W : Finset β) (ι : β → Fin n × Fin n) {st st' : RState n} {u : Fin n}
    (hcmp : ∀ x y, st.cmp x y → st'.cmp x y) (hQ : st'.Q u = st.Q u ∨ ¬ st.active u) :
    avail W ι st' u ⊆ avail W ι st u := by
  classical
  intro b hb
  simp only [avail, Finset.mem_filter] at hb ⊢
  refine ⟨hb.1, fun h => hb.2.1 (hcmp _ _ h), fun hq => ?_⟩
  rcases hQ with hQ | hQ
  · exact hb.2.2 (hQ.trans hq)
  · exact hQ ⟨ι b, hq, fun h => hb.2.1 (hcmp _ _ h)⟩

theorem avail_store_lt (W : Finset β) (ι : β → Fin n × Fin n) {st : RState n} {u : Fin n}
    {b0 : β} (hb0 : b0 ∈ W) (hcmp : ¬ st.cmp (ι b0).1 (ι b0).2) (hna : ¬ st.active u) :
    (avail W ι (st.store u (ι b0)) u).card + 1 ≤ (avail W ι st u).card := by
  classical
  have hmem : b0 ∈ avail W ι st u := by
    simp only [avail, Finset.mem_filter]
    exact ⟨hb0, hcmp, fun hq => hna ⟨ι b0, hq, hcmp⟩⟩
  have hsub : avail W ι (st.store u (ι b0)) u ⊆ (avail W ι st u).erase b0 := by
    intro b hb
    have hb' := avail_subset W ι (st := st) (st' := st.store u (ι b0)) (u := u)
      (fun _ _ h => h) (Or.inr hna) hb
    refine Finset.mem_erase.2 ⟨?_, hb'⟩
    rintro rfl
    simp only [avail, Finset.mem_filter, RState.store_Q_self] at hb
    exact hb.2.2 rfl
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have h2 := Finset.card_pos.2 ⟨b0, hmem⟩
  omega

/-- The number of witnesses that can still be stored, over all vertices. -/
noncomputable def bW (W : Fin n → Finset β) (ι : β → Fin n × Fin n) (st : RState n) : ℕ :=
  ∑ u, (avail (W u) ι st u).card

theorem bW_le (W : Fin n → Finset β) (ι : β → Fin n × Fin n) {st st' : RState n}
    (hcmp : ∀ x y, st.cmp x y → st'.cmp x y)
    (hQ : ∀ v, st'.Q v = st.Q v ∨ ¬ st.active v) : bW W ι st' ≤ bW W ι st :=
  Finset.sum_le_sum fun v _ => Finset.card_le_card (avail_subset _ _ hcmp (hQ v))

theorem bW_le_card (W : Fin n → Finset β) (ι : β → Fin n × Fin n) (st : RState n) :
    bW W ι st ≤ ∑ u, (W u).card :=
  Finset.sum_le_sum fun _ _ => Finset.card_le_card (by
    classical
    unfold avail
    exact Finset.filter_subset _ _)

theorem bW_store_le (W : Fin n → Finset β) (ι : β → Fin n × Fin n) {st : RState n} {u : Fin n}
    (q : Fin n × Fin n) (hna : ¬ st.active u) : bW W ι (st.store u q) ≤ bW W ι st := by
  refine bW_le W ι (fun _ _ h => h) fun v => ?_
  by_cases hv : v = u
  · subst hv; exact Or.inr hna
  · exact Or.inl (RState.store_Q_of_ne st _ hv)

theorem bW_store_lt (W : Fin n → Finset β) (ι : β → Fin n × Fin n) {st : RState n} {u : Fin n}
    {b0 : β} (hb0 : b0 ∈ W u) (hcmp : ¬ st.cmp (ι b0).1 (ι b0).2) (hna : ¬ st.active u) :
    bW W ι (st.store u (ι b0)) + 1 ≤ bW W ι st := by
  refine sum_add_one_le u (fun v => Finset.card_le_card (avail_subset _ _ (fun _ _ h => h) ?_))
    (avail_store_lt _ _ hb0 hcmp hna)
  by_cases hv : v = u
  · subst hv; exact Or.inr hna
  · exact Or.inl (RState.store_Q_of_ne st _ hv)

end Avail

theorem RState.cmp_admit (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) {st : RState n}
    (u : Fin n) {x y : Fin n} (h : st.cmp x y) : (st.admit G p u).cmp x y :=
  cmpOn_mono (fun _ _ ha hb he => ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb,
    (st.mem_admit_R u G p).2 (Or.inl he)⟩) (Finset.subset_insert _ _) h

theorem card_compl_admit (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) {st : RState n}
    {u : Fin n} (hu : u ∉ st.A) :
    (Finset.univ \ (st.admit G p u).A).card + 1 = (Finset.univ \ st.A).card := by
  have h1 : Finset.univ \ (st.admit G p u).A = (Finset.univ \ st.A).erase u := by
    ext v
    simp only [RState.admit_A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
      Finset.mem_erase]
    tauto
  have h2 : u ∈ Finset.univ \ st.A := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu⟩
  rw [h1, Finset.card_erase_of_mem h2]
  have := Finset.card_pos.2 ⟨u, h2⟩
  omega

/-! ### The potential decreases -/

section Potential

variable (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)

theorem potential_remove {st : RState n} {u : Fin n} {D : Finset (Fin n)} (hne : D.Nonempty)
    (hsub : D ⊆ st.T u) : potential (st.remove u D) < potential st := by
  classical
  have hT : ∑ v, ((st.remove u D).T v).card + 1 ≤ ∑ v, (st.T v).card := by
    refine sum_add_one_le u (fun v => Finset.card_le_card (st.remove_T_subset u v D)) ?_
    rw [RState.remove_T_self, Finset.card_sdiff_of_subset hsub]
    have h1 := Finset.card_pos.2 hne
    have h2 := Finset.card_le_card hsub
    omega
  have h3 : potential (st.remove u D)
      = ∑ v, ((st.remove u D).T v).card + (n + 1) * (Finset.univ \ st.A).card
        + (Finset.univ.filter fun v => v ∉ st.A ∧ ¬ st.active v).card := rfl
  rw [h3, potential]
  omega

theorem potential_admit {st : RState n} {u : Fin n} (hu : u ∉ st.A) :
    potential (st.admit G p u) < potential st := by
  classical
  have h1 := card_compl_admit G p hu
  have h2 : (Finset.univ.filter fun v => v ∉ (st.admit G p u).A ∧ ¬ (st.admit G p u).active v).card
      ≤ n := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have h3 : potential (st.admit G p u)
      = ∑ v, (st.T v).card + (n + 1) * (Finset.univ \ (st.admit G p u).A).card
        + (Finset.univ.filter fun v =>
            v ∉ (st.admit G p u).A ∧ ¬ (st.admit G p u).active v).card := rfl
  rw [h3, potential, ← h1, Nat.mul_succ]
  omega

theorem potential_store {st : RState n} {u : Fin n} {q : Fin n × Fin n} (hu : u ∉ st.A)
    (hna : ¬ st.active u) (hq : ¬ st.cmp q.1 q.2) :
    potential (st.store u q) < potential st := by
  classical
  have hmem : u ∈ Finset.univ.filter fun v => v ∉ st.A ∧ ¬ st.active v := by
    simp [hu, hna]
  have hsub : (Finset.univ.filter fun v => v ∉ (st.store u q).A ∧ ¬ (st.store u q).active v)
      ⊆ (Finset.univ.filter fun v => v ∉ st.A ∧ ¬ st.active v).erase u := by
    rw [Finset.subset_iff]
    intro v hv0
    have hv : v ∉ st.A ∧ ¬ (st.store u q).active v := (Finset.mem_filter.1 hv0).2
    have hvu : v ≠ u := by
      rintro rfl
      exact hv.2 ⟨q, RState.store_Q_self st v q, hq⟩
    refine Finset.mem_erase.2 ⟨hvu, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv.1, ?_⟩⟩
    rintro ⟨q', hq', hc⟩
    refine hv.2 ⟨q', ?_, hc⟩
    rw [RState.store_Q_of_ne st q hvu]; exact hq'
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have h2 := Finset.card_pos.2 ⟨u, hmem⟩
  have h3 : potential (st.store u q)
      = ∑ v, (st.T v).card + (n + 1) * (Finset.univ \ st.A).card
        + (Finset.univ.filter fun v =>
            v ∉ (st.store u q).A ∧ ¬ (st.store u q).active v).card := rfl
  rw [h3, potential]
  omega

end Potential

/-! ### The budget -/

section Count

variable (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
  (k1 : Fin n → Fin n → ℕ) (k2 : Fin n → Fin n × Fin n → ℕ)

/-- The pairs of elements of `S_u`. -/
noncomputable def Pset (u : Fin n) : Finset (Fin n × Fin n) :=
  (Sset G p π u ×ˢ Sset G p π u).filter fun q => q.1 < q.2

/-- The elements of `S_u` whose admission time is a strict record along the order of `N_u`. -/
noncomputable def rec1 (u : Fin n) : Finset (Fin n) :=
  recSet (Sset G p π u) (k1 u) (fun x => gam G p π (x, x))

/-- The pairs of `S_u` whose `γ` is a strict record along the order of the pairs. -/
noncomputable def rec2 (u : Fin n) : Finset (Fin n × Fin n) :=
  recSet (Pset G p π u) (k2 u) (gam G p π)

/-- The number of wrong elements still in the sets `T_u`. -/
noncomputable def bT (st : RState n) : ℕ := ∑ u, (st.T u \ Sset G p π u).card

/-- An amortized bound for the number of comparisons still to be made. -/
noncomputable def budget (st : RState n) : ℕ :=
  2 * bT G p π st + (Finset.univ \ st.A).card
    + bW (rec1 G p π k1) (fun x => (x, x)) st + 2 * bW (rec2 G p π k2) id st

variable {G p π}

theorem bT_remove {st : RState n} {u : Fin n} {D : Finset (Fin n)} (hne : D.Nonempty)
    (hsub : D ⊆ st.T u) (hD : ∀ z ∈ D, π u < π z) :
    bT G p π (st.remove u D) + 1 ≤ bT G p π st := by
  refine sum_add_one_le u (fun v => Finset.card_le_card
    (Finset.sdiff_subset_sdiff (st.remove_T_subset u v D) subset_rfl)) ?_
  rw [RState.remove_T_self]
  obtain ⟨z, hz⟩ := hne
  have hzS : z ∉ Sset G p π u := fun h => lt_asymm (hD z hz) (mem_Sset.1 h).2.2
  apply Nat.succ_le_of_lt
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl, fun hcon => ?_⟩
  have := hcon (Finset.mem_sdiff.2 ⟨hsub hz, hzS⟩)
  simp [hz] at this

theorem budget_remove {st : RState n} {u : Fin n} {D : Finset (Fin n)} (hne : D.Nonempty)
    (hsub : D ⊆ st.T u) (hD : ∀ z ∈ D, π u < π z) :
    budget G p π k1 k2 (st.remove u D) + 2 ≤ budget G p π k1 k2 st := by
  have h1 := bT_remove (G := G) (p := p) hne hsub hD
  have h2 : budget G p π k1 k2 (st.remove u D)
      = 2 * bT G p π (st.remove u D) + (Finset.univ \ st.A).card
        + bW (rec1 G p π k1) (fun x => (x, x)) st + 2 * bW (rec2 G p π k2) id st := rfl
  rw [h2, budget]
  omega

theorem budget_admit {st : RState n} {u : Fin n} (hu : u ∉ st.A) :
    budget G p π k1 k2 (st.admit G p u) + 1 ≤ budget G p π k1 k2 st := by
  have h1 := card_compl_admit G p hu
  have h2 := bW_le (rec1 G p π k1) (fun x => (x, x)) (st := st) (st' := st.admit G p u)
    (fun _ _ h => RState.cmp_admit G p u h) (fun _ => Or.inl rfl)
  have h3 := bW_le (rec2 G p π k2) id (st := st) (st' := st.admit G p u)
    (fun _ _ h => RState.cmp_admit G p u h) (fun _ => Or.inl rfl)
  have h4 : bT G p π (st.admit G p u) = bT G p π st := rfl
  rw [budget, budget, h4]
  omega

/-- If `x` and `y` are comparable now, then `γ(x, y) ≤ |A|`. -/
theorem Inv.gam_le_card (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st)
    {q : Fin n × Fin n} (h : st.cmp q.1 q.2) : gam G p π q ≤ st.A.card := by
  have h1 := (hI.cmp_iff hp).1 h
  rw [hI.A_adm] at h1
  exact gam_le h1

/-- If `x` and `y` are not comparable now, then `|A| < γ(x, y)`. -/
theorem Inv.card_lt_gam (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st)
    {q : Fin n × Fin n} (h : ¬ st.cmp q.1 q.2) : st.A.card < gam G p π q := by
  have h1 : ¬ tcmp G π st.A q.1 q.2 := fun h' => h ((hI.cmp_iff hp).2 h')
  rw [hI.A_adm] at h1
  refine lt_gam ?_ h1
  have := Finset.card_le_univ st.A
  simpa using this

/-- Storing a witness `{x}`: one comparison, paid by a strict record of admission times. -/
theorem budget_store_one (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st)
    {u : Fin n} {q : Fin n × Fin n} (hna : ¬ st.active u) (hq1 : q.1 ∈ Sset G p π u)
    (hq : ¬ st.cmp q.1 q.2) (heq : q.1 = q.2)
    (hfirst : ∀ x' ∈ st.T u, x' ∉ st.A → k1 u q.1 ≤ k1 u x') :
    budget G p π k1 k2 (st.store u q) + 1 ≤ budget G p π k1 k2 st := by
  have hq' : q = (q.1, q.1) := Prod.ext rfl heq.symm
  have hq'' : ¬ st.cmp q.1 q.1 := by rw [← heq] at hq; exact hq
  have hrec : q.1 ∈ rec1 G p π k1 u := by
    refine mem_recSet.2 ⟨hq1, fun x' hx' hlt => ?_⟩
    have hx'A : x' ∈ st.A := by
      by_contra hx'A
      exact absurd (hfirst x' (hI.S_sub u hx') hx'A) (not_le.2 hlt)
    have h1 : gam G p π (x', x') ≤ st.A.card :=
      hI.gam_le_card hp (q := (x', x')) (cmpOn_self.2 hx'A)
    have h2 : st.A.card < gam G p π (q.1, q.1) :=
      hI.card_lt_gam hp (q := (q.1, q.1)) hq''
    omega
  have h1 : bW (rec1 G p π k1) (fun x => (x, x)) (st.store u (q.1, q.1)) + 1
      ≤ bW (rec1 G p π k1) (fun x => (x, x)) st :=
    bW_store_lt (rec1 G p π k1) (fun x => (x, x)) (st := st) (b0 := q.1) hrec hq'' hna
  rw [← hq'] at h1
  have h2 := bW_store_le (rec2 G p π k2) id q hna
  have h3 : budget G p π k1 k2 (st.store u q)
      = 2 * bT G p π st + (Finset.univ \ st.A).card
        + bW (rec1 G p π k1) (fun x => (x, x)) (st.store u q)
        + 2 * bW (rec2 G p π k2) id (st.store u q) := rfl
  rw [h3, budget]
  omega

/-- Storing a witness `{x, y}`: two comparisons, paid by a strict record of `γ`. -/
theorem budget_store_two (hp : IsPrediction G p) {st : RState n} (hI : Inv G p π st)
    {u : Fin n} {q : Fin n × Fin n} (hna : ¬ st.active u) (hq1 : q.1 ∈ Sset G p π u)
    (hq2 : q.2 ∈ Sset G p π u) (hq : ¬ st.cmp q.1 q.2) (hlt : q.1 < q.2)
    (hfirst : ∀ q' : Fin n × Fin n, q'.1 ∈ st.T u → q'.2 ∈ st.T u → q'.1 < q'.2 →
      ¬ st.cmp q'.1 q'.2 → k2 u q ≤ k2 u q') :
    budget G p π k1 k2 (st.store u q) + 2 ≤ budget G p π k1 k2 st := by
  have hrec : q ∈ rec2 G p π k2 u := by
    refine mem_recSet.2 ⟨?_, fun q' hq' hlt' => ?_⟩
    · simp only [Pset, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq1, hq2⟩, hlt⟩
    · simp only [Pset, Finset.mem_filter, Finset.mem_product] at hq'
      have hc : st.cmp q'.1 q'.2 := by
        by_contra hc
        exact absurd (hfirst q' (hI.S_sub u hq'.1.1) (hI.S_sub u hq'.1.2) hq'.2 hc)
          (not_le.2 hlt')
      have h1 := hI.gam_le_card hp hc
      have h2 := hI.card_lt_gam hp hq
      omega
  have h1 := bW_store_lt (rec2 G p π k2) id (st := st) (b0 := q) hrec hq hna
  have h2 := bW_store_le (rec1 G p π k1) (fun x => (x, x)) q hna
  have h3 : budget G p π k1 k2 (st.store u q)
      = 2 * bT G p π st + (Finset.univ \ st.A).card
        + bW (rec1 G p π k1) (fun x => (x, x)) (st.store u q)
        + 2 * bW (rec2 G p π k2) id (st.store u q) := rfl
  rw [h3, budget]
  simp only [id] at h1
  omega

/-- One iteration on the true order keeps the invariant, pays for its comparisons, and
decreases the potential. -/
theorem step_true (hp : IsPrediction G p) {st : RState n} {act : Act n} (hI : Inv G p π st)
    (h : plan G p k1 k2 st = some act) :
    Inv G p π (act.next st (ord π)) ∧
    act.qs.length + budget G p π k1 k2 (act.next st (ord π)) ≤ budget G p π k1 k2 st ∧
    potential (act.next st (ord π)) < potential st := by
  obtain ⟨huA, hna, hmin, -⟩ := plan_cases h
  rcases step_cases hI h with ⟨D, hne, hsub, hD, hnext⟩ | ⟨hc, hTS, hnext, hlen⟩ |
    ⟨q, hnext, hq1, hq2, hq, hrec⟩
  · rw [hnext]
    refine ⟨hI.remove hD, ?_, potential_remove hne hsub⟩
    have h1 := budget_remove (G := G) (p := p) k1 k2 hne hsub hD
    have h2 := plan_qs_length h
    omega
  · rw [hnext]
    refine ⟨hI.admit hp huA hmin hc hTS, ?_, potential_admit G p huA⟩
    have h1 := budget_admit (G := G) (p := p) (π := π) k1 k2 huA
    omega
  · rw [hnext]
    refine ⟨hI.store hq1 hq2, ?_, potential_store huA hna hq⟩
    rcases hrec with ⟨heq, hlen, hfirst⟩ | ⟨hlt, hlen, hfirst⟩
    · have h1 := budget_store_one k1 k2 hp hI hna hq1 hq heq hfirst
      omega
    · have h1 := budget_store_two k1 k2 hp hI hna hq1 hq2 hq hlt hfirst
      omega

/-- The run on the true order: within `potential st` iterations it stops, the invariant holds
at the end, and the number of comparisons is at most the budget. -/
theorem run_true (hp : IsPrediction G p) :
    ∀ (k : ℕ) (st : RState n), Inv G p π st → potential st ≤ k →
      Inv G p π (runP (rstep G p k1 k2) (ord π) k st) ∧
      plan G p k1 k2 (runP (rstep G p k1 k2) (ord π) k st) = none ∧
      costP (rstep G p k1 k2) (ord π) k st ≤ budget G p π k1 k2 st := by
  intro k
  induction k with
  | zero =>
    intro st hI hpot
    refine ⟨hI, ?_, Nat.zero_le _⟩
    cases hpl : plan G p k1 k2 st with
    | none => exact hpl
    | some act =>
      have := (step_true k1 k2 hp hI hpl).2.2
      omega
  | succ k ih =>
    intro st hI hpot
    cases hpl : plan G p k1 k2 st with
    | none =>
      rw [run_succ_none _ _ hpl, cost_succ_none _ _ hpl]
      exact ⟨hI, hpl, Nat.zero_le _⟩
    | some act =>
      obtain ⟨hI', hb, hlt⟩ := step_true k1 k2 hp hI hpl
      obtain ⟨h1, h2, h3⟩ := ih (act.next st (ord π)) hI' (by omega)
      rw [run_succ_some _ _ hpl, cost_succ_some _ _ hpl]
      exact ⟨h1, h2, by omega⟩

/-- The iterations stop only when every vertex is admitted. -/
theorem final_A (hp : IsPrediction G p) (hπ : IsHamOrder G π) {st : RState n}
    (hI : Inv G p π st) (hnone : plan G p k1 k2 st = none) : st.A = Finset.univ := by
  by_contra hA
  obtain ⟨u, hu⟩ := exists_ready p hπ hA
  refine plan_eq_none.1 hnone ⟨u, hu.1, ?_⟩
  rintro ⟨q, hq, hncmp⟩
  obtain ⟨hq1, hq2⟩ := hI.Q_sub u q hq
  exact hncmp ((hI.cmp_iff hp).2 (hu.2 _ hq1 _ hq2))

end Count

/-! ### The output -/

/-- The only order in which every pair of consecutive vertices of `π` is ordered as in `π` is
`π` itself. -/
theorem perm_unique (π π' : Equiv.Perm (Fin n))
    (h : ∀ x y, (π x : ℕ) + 1 = (π y : ℕ) → π' x < π' y) : π' = π := by
  have hstep : ∀ (d : ℕ) (i j : Fin n), (j : ℕ) = (i : ℕ) + d + 1 →
      π' (π.symm i) < π' (π.symm j) := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      exact h _ _ (by simp [hij])
    | succ d ih =>
      intro i j hij
      have hlt : (i : ℕ) + 1 < n := by have := j.isLt; omega
      have h1 : π' (π.symm i) < π' (π.symm ⟨(i : ℕ) + 1, hlt⟩) := h _ _ (by simp)
      have h2 := ih ⟨(i : ℕ) + 1, hlt⟩ j (by simp; omega)
      exact h1.trans h2
  have hmono : StrictMono fun i : Fin n => π' (π.symm i) := by
    intro i j hij
    have := Fin.lt_def.1 hij
    exact hstep ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
  have hid : ∀ i : Fin n, π' (π.symm i) = i := fun i =>
    le_antisymm hmono.apply_le hmono.le_apply
  apply Equiv.ext
  intro x
  have := hid (π x)
  simpa using this

section Output

variable {G : SimpleGraph (Fin n)} {p : Fin n → Fin n → Bool} {π : Equiv.Perm (Fin n)}

/-- At the end all edges are recorded with their true directions, and the only compatible
order is `π`. -/
theorem output_eq (hp : IsPrediction G p) (hπ : IsHamOrder G π) {st : RState n}
    (hI : Inv G p π st) (hA : st.A = Finset.univ) : output st = π := by
  classical
  have hex : ∃ π' : Equiv.Perm (Fin n), ∀ e ∈ st.R, π' e.1 < π' e.2 :=
    ⟨π, fun e he => (hI.R_true e he).2⟩
  rw [output, dite_eq_left hex]
  refine perm_unique π _ fun x y hxy => ?_
  have hadj : G.Adj x y := hπ x y hxy
  have hlt : π x < π y := Fin.lt_def.2 (by omega)
  have hrec : st.rel x y :=
    (hI.rel_iff hp (by rw [hA]; exact Finset.mem_univ _) (by rw [hA]; exact Finset.mem_univ _)).2
      ⟨hadj, hlt⟩
  exact hex.choose_spec (x, y) hrec

end Output

end Repair

end GenSort
