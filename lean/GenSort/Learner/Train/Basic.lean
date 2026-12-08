import GenSort.Learner.Train.Defs

/-!
# Training of one class: general facts about the definitions

Shared lemmas on the definitions of `Defs.lean` (nothing here mentions `ord π`).

* expectations: `Dist.E_E_comm`, `Dist.pi_E_mul_of_ne`
* ranks: `rankAbove_nil`, `rankAbove_cons`, `rankAbove_irrefl`, `rankAbove_asymm`,
  `rankAbove_trans`, `rankAbove_trichotomous`, `rankAbove_append_of_prefix`
* table and slots: `Table.mem_B`, `Table.B_subset`, `Table.card_N_le`, `Table.N_subset_heads`, `Table.eq_of_head_star`,
  `Table.slot_eq_some_iff`, `Table.slot_mem`, `Table.exists_slot`, `Table.slot_inj`,
  `Table.slot_eq_none_iff`
* pilots: `pilotP`, `pilotDist_E`, `pilotDist_E_ite`, `pilotP_mul_D_le`, `pilotP_le`,
  `pilotsDist_E_eval`, `pilotsDist_E_card`
* records: `mem_recs`, `recs_sublist`, `length_recs_le`, `length_recs_eq_card`,
  `firstRecs_eq_getElem`, `firstRecs_mem`, `exists_pos_firstRecs`
* scan order: `mem_scanOrder`, `scanOrder_nodup`, `scanOrder_pairwise`
* scan: `scanList_sublist`, `mem_scanList_of`, `scanList_card`, `scanCov_subset`,
  `scanList_stars_nodup`, `scanList_N_nonempty`
* output: `trainFn_pilots`, `trainFn_complete`, `trainOut_spec`
-/

namespace GenSort

variable {n : ℕ}

/-! ### Expectations -/

/-- Fubini for two independent draws written as nested expectations. -/
theorem Dist.E_E_comm {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (d : Dist Ω) (d' : Dist Ω')
    (f : Ω → Ω' → ℝ) :
    (d.E fun x => d'.E fun y => f x y) = d'.E fun y => d.E fun x => f x y := by
  rw [← Dist.prod_E d d' (fun p => f p.1 p.2), Dist.prod_E']

/-- Functions of two distinct coordinates of a product are uncorrelated. -/
theorem Dist.pi_E_mul_of_ne {ι Ω : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (d : ι → Dist Ω) {a b : ι} (hab : a ≠ b) (f g : Ω → ℝ) :
    (Dist.pi d).E (fun e => f (e a) * g (e b)) = (d a).E f * (d b).E g := by
  have h := Dist.pi_E_prod d (fun i x => if i = a then f x else if i = b then g x else 1)
  have h1 : ∀ e : ι → Ω,
      (∏ i, if i = a then f (e i) else if i = b then g (e i) else 1) = f (e a) * g (e b) := by
    intro e
    rw [Finset.prod_eq_mul a b hab]
    · simp [hab.symm]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  have h2 : (∏ i, (d i).E fun x => if i = a then f x else if i = b then g x else 1)
      = (d a).E f * (d b).E g := by
    rw [Finset.prod_eq_mul a b hab]
    · simp [hab.symm]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  simp only [h1] at h
  rw [h, h2]

/-! ### Ranks -/

section Ranks

variable (T : Table n)

theorem rankAbove_nil (x z : Copy n) : rankAbove T [] x z ↔ copyId x < copyId z := by
  simp [rankAbove, bitVec]

theorem rankAbove_cons (v : Copy n) (l : List (Copy n)) (x z : Copy n) :
    rankAbove T (v :: l) x z ↔
      (x ∉ T.N v ∧ z ∈ T.N v) ∨ ((x ∈ T.N v ↔ z ∈ T.N v) ∧ rankAbove T l x z) := by
  unfold rankAbove bitVec
  rw [List.map_cons, List.map_cons, List.cons_lt_cons_iff, List.cons_eq_cons]
  by_cases hx : x ∈ T.N v <;> by_cases hz : z ∈ T.N v <;> simp [hx, hz]

theorem rankAbove_irrefl (ret : List (Copy n)) (x : Copy n) : ¬ rankAbove T ret x x := by
  induction ret with
  | nil => simp [rankAbove_nil]
  | cons v l ih => simp [rankAbove_cons, ih]

theorem rankAbove_asymm (ret : List (Copy n)) {x z : Copy n} (h : rankAbove T ret x z) :
    ¬ rankAbove T ret z x := by
  induction ret with
  | nil =>
    rw [rankAbove_nil] at h ⊢
    omega
  | cons v l ih =>
    rw [rankAbove_cons] at h ⊢
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h3 h2
      · exact h1 (h3.mp h2)
    · rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h3 (h1.mp h4)
      · exact ih h4 h2

theorem rankAbove_trans (ret : List (Copy n)) {x y z : Copy n} (h : rankAbove T ret x y)
    (h' : rankAbove T ret y z) : rankAbove T ret x z := by
  induction ret with
  | nil =>
    rw [rankAbove_nil] at h h' ⊢
    omega
  | cons v l ih =>
    rw [rankAbove_cons] at h h' ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd h2 h3
      · exact Or.inl ⟨h1, h3.mp h2⟩
    · rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨fun hx => h3 (h1.mp hx), h4⟩
      · exact Or.inr ⟨h1.trans h3, ih h2 h4⟩

theorem rankAbove_trichotomous (ret : List (Copy n)) {x z : Copy n} (hxz : x ≠ z) :
    rankAbove T ret x z ∨ rankAbove T ret z x := by
  induction ret with
  | nil =>
    simp only [rankAbove_nil]
    have hne : copyId x ≠ copyId z := fun h => hxz (copyId_injective h)
    omega
  | cons v l ih =>
    simp only [rankAbove_cons]
    by_cases hx : x ∈ T.N v <;> by_cases hz : z ∈ T.N v <;> simp [hx, hz, ih]

/-- If `x` lies in no star of the list `l₁` and `z` lies in one of them, then `x` ranks
strictly above `z` for every list that starts with `l₁`. -/
theorem rankAbove_append_of_prefix (l₁ l₂ : List (Copy n)) {x z : Copy n}
    (hx : ∀ v ∈ l₁, x ∉ T.N v) (hz : ∃ v ∈ l₁, z ∈ T.N v) : rankAbove T (l₁ ++ l₂) x z := by
  induction l₁ with
  | nil =>
    obtain ⟨v, hv, _⟩ := hz
    exact absurd hv List.not_mem_nil
  | cons v l ih =>
    rw [List.cons_append, rankAbove_cons]
    have hxv : x ∉ T.N v := hx v List.mem_cons_self
    by_cases hzv : z ∈ T.N v
    · exact Or.inl ⟨hxv, hzv⟩
    · refine Or.inr ⟨by simp [hxv, hzv], ih (fun w hw => hx w (List.mem_cons_of_mem _ hw)) ?_⟩
      obtain ⟨w, hw, hzw⟩ := hz
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd hzw hzv
      · exact ⟨w, hw', hzw⟩

end Ranks

/-! ### The table and its slots -/

section Slots

variable (T : Table n)

theorem Table.mem_B (o : Fin n → Fin n → Bool) (c : Cell n) :
    c ∈ T.B o ↔ c ∈ T.F ∧ cellPos o c = true := by
  unfold Table.B
  rw [Finset.mem_filter]

theorem Table.B_subset (o : Fin n → Fin n → Bool) : T.B o ⊆ T.F :=
  Finset.filter_subset _ _

theorem Table.card_N_le (v : Copy n) : (T.N v).card ≤ T.D :=
  le_trans Finset.card_image_le (T.star_card v)

theorem Table.N_subset_heads (v : Copy n) : T.N v ⊆ T.F.image T.head :=
  Finset.image_subset_image (Finset.filter_subset _ _)

/-- A cell of the table is determined by its head and its star. -/
theorem Table.eq_of_head_star {c c' : Cell n} (hc : c ∈ T.F) (hc' : c' ∈ T.F)
    (hh : T.head c = T.head c') (hs : T.star c = T.star c') : c = c' := by
  have h1 : c.1 = c'.1 := by rw [← T.head_fst c hc, ← T.head_fst c' hc', hh]
  have h2 : c.2 = c'.2 := by rw [← T.star_fst c hc, ← T.star_fst c' hc', hs]
  exact Prod.ext h1 h2

/-- The stars of the cells of the table are stars with a nonempty set of heads. -/
theorem Table.star_mem_of_N_nonempty {v : Copy n} (h : (T.N v).Nonempty) :
    v ∈ T.F.image T.star := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨c, hc, hs, _⟩ := (T.mem_N v x).mp hx
  exact Finset.mem_image.mpr ⟨c, hc, hs⟩

theorem Table.slot_eq_some_iff (v : Copy n) (s : Fin T.D) (x : Copy n) :
    T.slot v s = some x ↔ ∃ h : s.val < (T.N v).toList.length, (T.N v).toList[s.val] = x := by
  unfold Table.slot
  rw [List.getElem?_eq_some_iff]

theorem Table.slot_mem {v : Copy n} {s : Fin T.D} {x : Copy n} (h : T.slot v s = some x) :
    x ∈ T.N v := by
  obtain ⟨hs, rfl⟩ := (T.slot_eq_some_iff v s x).mp h
  exact Finset.mem_toList.mp (List.getElem_mem hs)

theorem Table.slot_eq_none_iff (v : Copy n) (s : Fin T.D) :
    T.slot v s = none ↔ (T.N v).card ≤ s.val := by
  unfold Table.slot
  rw [List.getElem?_eq_none_iff, Finset.length_toList]

/-- Every head of a star is held by one of its slots. -/
theorem Table.exists_slot {v x : Copy n} (hx : x ∈ T.N v) : ∃ s : Fin T.D, T.slot v s = some x := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
  have hi' : i < T.D := by
    rw [Finset.length_toList] at hi
    exact lt_of_lt_of_le hi (T.card_N_le v)
  exact ⟨⟨i, hi'⟩, (T.slot_eq_some_iff v _ x).mpr ⟨hi, hix⟩⟩

/-- Distinct slots hold distinct heads. -/
theorem Table.slot_inj {v : Copy n} {s s' : Fin T.D} {x : Copy n} (h : T.slot v s = some x)
    (h' : T.slot v s' = some x) : s = s' := by
  obtain ⟨hs, h1⟩ := (T.slot_eq_some_iff v s x).mp h
  obtain ⟨hs', h2⟩ := (T.slot_eq_some_iff v s' x).mp h'
  have hnd : (T.N v).toList.Nodup := Finset.nodup_toList _
  exact Fin.ext ((hnd.getElem_inj_iff).mp (h1.trans h2.symm))

end Slots

/-! ### Pilots -/

section Pilots

variable (T : Table n)

/-- The pilot probability `min(1, h₀/D)`, as `min(h₀, D) / D`. -/
noncomputable def pilotP : ℝ := ((min h0 T.D : ℕ) : ℝ) / T.D

theorem pilotND_total : (pilotND T).total = T.D := by
  have := T.D_pos
  unfold NDist.total pilotND
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  omega

theorem pilotP_nonneg : 0 ≤ pilotP T := by
  unfold pilotP
  positivity

theorem pilotP_le_one : pilotP T ≤ 1 := by
  unfold pilotP
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  rw [div_le_one hD]
  exact_mod_cast min_le_right h0 T.D

/-- `p D ≤ h₀`. -/
theorem pilotP_mul_D_le : pilotP T * T.D ≤ h0 := by
  unfold pilotP
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  rw [div_mul_cancel₀ _ hD.ne']
  exact_mod_cast min_le_left h0 T.D

theorem pilotP_le : pilotP T ≤ h0 / T.D := by
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  rw [le_div_iff₀ hD]
  exact pilotP_mul_D_le T

theorem pilotDist_E (f : Bool → ℝ) :
    (pilotDist T).E f = pilotP T * f true + (1 - pilotP T) * f false := by
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  have hsub : ((T.D - min h0 T.D : ℕ) : ℝ) = (T.D : ℝ) - ((min h0 T.D : ℕ) : ℝ) :=
    Nat.cast_sub (min_le_right h0 T.D)
  unfold Dist.E pilotDist
  rw [Fintype.sum_bool]
  simp only [NDist.toDist_w, pilotND_total]
  simp only [pilotND, ite_true, Bool.false_eq_true, ite_false, pilotP]
  rw [hsub]
  field_simp

/-- A copy is a pilot with probability `pilotP`. -/
theorem pilotDist_E_ite : (pilotDist T).E (fun b => if b = true then 1 else 0) = pilotP T := by
  rw [pilotDist_E]
  simp

theorem pilotsDist_E_eval (x : Copy n) (f : Bool → ℝ) :
    (pilotsDist T).E (fun p => f (p x)) = (pilotDist T).E f :=
  Dist.pi_E_eval _ x f

/-- The expected number of elements of a finite set whose copy (under `g`) is a pilot. -/
theorem pilotsDist_E_card {α : Type} (S : Finset α) (g : α → Copy n) :
    (pilotsDist T).E (fun p => ((S.filter fun a => p (g a) = true).card : ℝ))
      = S.card * pilotP T := by
  have h : ∀ p : Copy n → Bool, ((S.filter fun a => p (g a) = true).card : ℝ)
      = ∑ a ∈ S, if p (g a) = true then (1 : ℝ) else 0 := by
    intro p
    rw [Finset.card_filter]
    push_cast
    rfl
  simp only [h]
  rw [Dist.E_sum]
  have h2 : ∀ a ∈ S, (pilotsDist T).E (fun p => if p (g a) = true then (1 : ℝ) else 0)
      = pilotP T := by
    intro a _
    rw [pilotsDist_E_eval T (g a) (fun b => if b = true then 1 else 0), pilotDist_E_ite]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

end Pilots

/-! ### Records -/

section Records

variable {Ω : Type} [DecidableEq Ω] {m : ℕ}

theorem mem_recs (c : Fin m → Ω) (B : Finset Ω) (x : Ω) :
    x ∈ recs c B ↔ x ∈ B ∧ ∃ i, c i = x := by
  unfold recs
  rw [List.mem_filter, List.mem_ofFn']
  simp [and_comm]

theorem recs_sublist (c : Fin m → Ω) (B : Finset Ω) : (recs c B).Sublist (List.ofFn c) :=
  List.filter_sublist

theorem length_recs_le (c : Fin m → Ω) (B : Finset Ω) : (recs c B).length ≤ m := by
  have h := (recs_sublist c B).length_le
  rwa [List.length_ofFn] at h

/-- The number of records is the number of batch positions whose entry is in `B`. -/
theorem length_recs_eq_card (c : Fin m → Ω) (B : Finset Ω) :
    (recs c B).length = (Finset.univ.filter fun i => c i ∈ B).card := by
  unfold recs
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  have hnd : ((List.finRange m).filter ((fun x => decide (x ∈ B)) ∘ c)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, List.toFinset_finRange]
  congr 1

theorem firstRecs_eq_getElem [Inhabited Ω] (c : Fin m → Ω) (B : Finset Ω) (N : ℕ) (j : Fin N)
    (h : j.val < (recs c B).length) : firstRecs c B N j = (recs c B)[j.val] := by
  simp only [firstRecs, List.getD_eq_getElem _ _ h]

/-- In a complete class the first `N` records are records. -/
theorem firstRecs_mem [Inhabited Ω] (c : Fin m → Ω) (B : Finset Ω) (N : ℕ)
    (h : N ≤ (recs c B).length) (j : Fin N) : firstRecs c B N j ∈ B := by
  rw [firstRecs_eq_getElem c B N j (lt_of_lt_of_le j.isLt h)]
  exact ((mem_recs c B _).mp (List.getElem_mem _)).1

/-- In a complete class the first `N` records sit at distinct positions of the batch. -/
theorem exists_pos_firstRecs [Inhabited Ω] (c : Fin m → Ω) (B : Finset Ω) (N : ℕ)
    (h : N ≤ (recs c B).length) :
    ∃ pos : Fin N → Fin m, Function.Injective pos ∧ ∀ j, c (pos j) = firstRecs c B N j := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (recs_sublist c B)
  have hlen : (List.ofFn c).length = m := List.length_ofFn
  refine ⟨fun j => Fin.cast hlen (f ⟨j.val, lt_of_lt_of_le j.isLt h⟩), ?_, ?_⟩
  · intro j j' hjj'
    have h1 : f ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = f ⟨j'.val, lt_of_lt_of_le j'.isLt h⟩ :=
      Fin.cast_injective hlen hjj'
    have h2 := f.injective h1
    exact Fin.ext (Fin.mk.inj h2)
  · intro j
    rw [firstRecs_eq_getElem c B N j (lt_of_lt_of_le j.isLt h)]
    have h1 := hf ⟨j.val, lt_of_lt_of_le j.isLt h⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h1
    rw [h1]
    rfl

end Records

/-! ### The scan order -/

section ScanOrder

variable {N : ℕ} (A : Finset (Fin N × Fin N)) (U : Finset (Fin N))

theorem mem_scanOrder (j : Fin N) : j ∈ scanOrder A U ↔ j ∈ U := by
  unfold scanOrder
  exact Finset.mem_sort _

theorem scanOrder_nodup : (scanOrder A U).Nodup := by
  unfold scanOrder
  exact Finset.sort_nodup _ _

theorem scanOrder_pairwise : (scanOrder A U).Pairwise (scanLE (depth A)) := by
  unfold scanOrder
  exact Finset.pairwise_sort _ _

end ScanOrder

/-! ### The scan -/

section Scan

variable (T : Table n) (k : ℕ) {N : ℕ} (e : Fin N → Cell n)

theorem scanList_nil (Y : Finset (Copy n)) : scanList T k e [] Y = [] := rfl

theorem scanList_cons (j : Fin N) (l : List (Fin N)) (Y : Finset (Copy n)) :
    scanList T k e (j :: l) Y =
      if k < (T.N (T.star (e j)) \ Y).card then
        j :: scanList T k e l (Y ∪ T.N (T.star (e j)))
      else scanList T k e l Y := rfl

theorem scanCov_nil (Y : Finset (Copy n)) : scanCov T k e [] Y = Y := rfl

theorem scanCov_cons (j : Fin N) (l : List (Fin N)) (Y : Finset (Copy n)) :
    scanCov T k e (j :: l) Y =
      if k < (T.N (T.star (e j)) \ Y).card then scanCov T k e l (Y ∪ T.N (T.star (e j)))
      else scanCov T k e l Y := rfl

/-- The retained records form a sublist of the scanned list. -/
theorem scanList_sublist (l : List (Fin N)) (Y : Finset (Copy n)) :
    (scanList T k e l Y).Sublist l := by
  induction l generalizing Y with
  | nil => exact List.Sublist.refl _
  | cons j l ih =>
    rw [scanList_cons]
    split_ifs
    · exact (ih _).cons_cons j
    · exact (ih _).cons j

theorem mem_of_mem_scanList {l : List (Fin N)} {Y : Finset (Copy n)} {j : Fin N}
    (h : j ∈ scanList T k e l Y) : j ∈ l :=
  (scanList_sublist T k e l Y).subset h

/-- The covered set only grows, and only by heads of the table. -/
theorem subset_scanCov (l : List (Fin N)) (Y : Finset (Copy n)) : Y ⊆ scanCov T k e l Y := by
  induction l generalizing Y with
  | nil => exact Finset.Subset.refl _
  | cons j l ih =>
    rw [scanCov_cons]
    split_ifs
    · exact Finset.subset_union_left.trans (ih _)
    · exact ih _

theorem scanCov_subset (l : List (Fin N)) (Y : Finset (Copy n)) :
    scanCov T k e l Y ⊆ Y ∪ T.F.image T.head := by
  induction l generalizing Y with
  | nil => exact Finset.subset_union_left
  | cons j l ih =>
    rw [scanCov_cons]
    split_ifs
    · refine (ih _).trans (Finset.union_subset (Finset.union_subset Finset.subset_union_left ?_)
        Finset.subset_union_right)
      exact (T.N_subset_heads _).trans Finset.subset_union_right
    · exact ih _

/-- Every retention adds more than `k` left copies to the covered set. -/
theorem scanList_card (l : List (Fin N)) (Y : Finset (Copy n)) :
    (scanList T k e l Y).length * (k + 1) + Y.card ≤ (scanCov T k e l Y).card := by
  induction l generalizing Y with
  | nil => simp [scanList_nil, scanCov_nil]
  | cons j l ih =>
    rw [scanList_cons, scanCov_cons]
    split_ifs with h
    · have h1 := ih (Y ∪ T.N (T.star (e j)))
      have h2 : (Y ∪ T.N (T.star (e j))).card = Y.card + (T.N (T.star (e j)) \ Y).card := by
        rw [← Finset.union_sdiff_self_eq_union,
          Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega
    · exact ih Y

/-- The star of a retained record has a head outside the set covered at the start. -/
theorem scanList_not_subset (l : List (Fin N)) (Y : Finset (Copy n)) {j : Fin N}
    (h : j ∈ scanList T k e l Y) : ¬ T.N (T.star (e j)) ⊆ Y := by
  induction l generalizing Y with
  | nil => simp [scanList_nil] at h
  | cons i l ih =>
    rw [scanList_cons] at h
    split_ifs at h with hi
    · rcases List.mem_cons.mp h with rfl | h'
      · intro hsub
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty] at hi
        exact Nat.not_lt_zero _ hi
      · exact fun hsub => ih _ h' (hsub.trans Finset.subset_union_left)
    · exact ih _ h

/-- The star of a retained record has a head. -/
theorem scanList_N_nonempty (l : List (Fin N)) (Y : Finset (Copy n)) {j : Fin N}
    (h : j ∈ scanList T k e l Y) : (T.N (T.star (e j))).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  exact scanList_not_subset T k e l Y h (by rw [hne]; exact Finset.empty_subset _)

/-- The stars of the retained records are distinct. -/
theorem scanList_stars_nodup (l : List (Fin N)) (Y : Finset (Copy n)) :
    ((scanList T k e l Y).map fun j => T.star (e j)).Nodup := by
  induction l generalizing Y with
  | nil => simp [scanList_nil]
  | cons i l ih =>
    rw [scanList_cons]
    split_ifs with hi
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _⟩
      intro hmem
      obtain ⟨j, hj, hji⟩ := List.mem_map.mp hmem
      refine scanList_not_subset T k e l _ hj ?_
      rw [hji]
      exact Finset.subset_union_right
    · exact ih _

end Scan

/-! ### The output -/

section Output

variable (T : Table n)

@[simp] theorem trainFn_pilots (m : ℕ) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n) :
    (trainFn T m o pilots refs batch).pilots = pilots := by
  unfold trainFn
  cases trainRecs T o batch <;> rfl

/-- The class is complete iff the batch has at least `N` records. -/
theorem trainFn_complete (m : ℕ) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n) :
    (trainFn T m o pilots refs batch).complete = true ↔
      NOf n T.D ≤ (recs batch (T.B o)).length := by
  by_cases hn : 0 < n
  · have : Inhabited (Cell n) := cellInh hn
    rw [trainFn_eq]
    split_ifs with h
    · simp [trainOut, h]
    · simp [incompleteOut, h]
  · have hm : (recs batch (T.B o)).length = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro c
      exact absurd c.1.pos hn
    have hN : 0 < NOf n T.D := Nat.mul_pos (by norm_num [C0]) (Nat.succ_pos _)
    unfold trainFn trainRecs
    rw [dite_eq_right hn]
    simp only [incompleteOut, Bool.false_eq_true, false_iff, not_le, hm]
    exact hN

/-- The retained stars of a complete class with records `e` are at most `q` distinct stars of
the table, and the rank correction flips cells of the table. -/
theorem trainOut_spec (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (e : Fin N → Cell n) :
    (trainOut T o pilots refs e).ret.length ≤ qOf n T.D ∧
    (trainOut T o pilots refs e).ret.Nodup ∧
    (∀ v ∈ (trainOut T o pilots refs e).ret, v ∈ T.F.image T.star) ∧
    (trainOut T o pilots refs e).rankFlip ⊆ T.F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (retOf T o pilots e).length ≤ qOf n T.D
    unfold retOf retIdx retIdxOf
    rw [List.length_map]
    have h1 := scanList_card T (kOf T.D) e
      (scanOrder (arcs T o pilots e) (unflagged T o pilots e)) ∅
    have h2 := Finset.card_le_card (scanCov_subset T (kOf T.D) e
      (scanOrder (arcs T o pilots e) (unflagged T o pilots e)) ∅)
    rw [Finset.empty_union] at h2
    have h3 := T.heads_card
    rw [Finset.card_empty, add_zero] at h1
    unfold qOf
    rw [Nat.le_div_iff_mul_le (by omega : 0 < kOf T.D + 1)]
    omega
  · exact scanList_stars_nodup T (kOf T.D) e _ ∅
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact T.star_mem_of_N_nonempty (scanList_N_nonempty T (kOf T.D) e _ ∅ hj)
  · exact Finset.filter_subset _ _

end Output

end GenSort
