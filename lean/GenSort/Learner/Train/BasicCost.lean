import GenSort.Learner.Train.Basic

/-!
# Training of one class: the number of comparisons (field `cost`)

`train_cost_eq` gives the cost as the expectation of `trainComps`: the cells of the batch (at
most `m`), the cells for the flags of the record stars (at most `h₀` per record in expectation
over the pilots, and at most `m` records), and the cells of the head tests.  A head test is
charged to an ordered pair of distinct batch positions `(a, b)` with the `b`-th cell positive,
and it is a cell with the head of the `a`-th cell and the star of the `b`-th cell; the expected
number of such cells is at most `(|B|/f) (D²/f)` for every pair.
-/

namespace GenSort

variable {n : ℕ}

/-! ### The batch -/

theorem card_batchCells_le (T : Table n) {m : ℕ} (batch : Fin m → Cell n) :
    (batchCells T batch).card ≤ m := by
  have hsub : batchCells T batch ⊆ Finset.univ.image batch := by
    intro c hc
    rw [batchCells, Finset.mem_filter] at hc
    obtain ⟨_, i, rfl⟩ := hc
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  calc (batchCells T batch).card ≤ (Finset.univ.image batch).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

/-! ### The flags -/

theorem card_flagCells_le (T : Table n) (pilots : Copy n → Bool) {N : ℕ} (e : Fin N → Cell n) :
    (flagCells T pilots e).card ≤ ∑ j : Fin N,
      ((T.F.filter fun c => T.star c = T.star (e j)).filter
        fun c => pilots (T.head c) = true).card := by
  have hsub : flagCells T pilots e ⊆ Finset.univ.biUnion fun j : Fin N =>
      (T.F.filter fun c => T.star c = T.star (e j)).filter fun c => pilots (T.head c) = true := by
    intro c hc
    rw [flagCells, Finset.mem_filter] at hc
    obtain ⟨hcF, hp, j, hj⟩ := hc
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, by simp [hcF, hj, hp]⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The flags cost at most `h₀` per record star in expectation over the pilots. -/
theorem E_card_flagCells_le (T : Table n) {N : ℕ} (e : Fin N → Cell n) :
    (pilotsDist T).E (fun pilots => ((flagCells T pilots e).card : ℝ)) ≤ N * h0 := by
  calc (pilotsDist T).E (fun pilots => ((flagCells T pilots e).card : ℝ))
      ≤ (pilotsDist T).E (fun pilots => ∑ j : Fin N,
          (((T.F.filter fun c => T.star c = T.star (e j)).filter
            fun c => pilots (T.head c) = true).card : ℝ)) := by
        refine Dist.E_mono' _ fun pilots => ?_
        exact_mod_cast card_flagCells_le T pilots e
    _ = ∑ j : Fin N, ((T.F.filter fun c => T.star c = T.star (e j)).card : ℝ) * pilotP T := by
        rw [Dist.E_sum]
        exact Finset.sum_congr rfl fun j _ => pilotsDist_E_card T _ T.head
    _ ≤ ∑ _j : Fin N, (h0 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ((T.F.filter fun c => T.star c = T.star (e j)).card : ℝ) ≤ T.D := by
          exact_mod_cast T.star_card _
        exact (mul_le_mul_of_nonneg_right h1 (pilotP_nonneg T)).trans
          (by rw [mul_comm]; exact pilotP_mul_D_le T)
    _ = N * h0 := by simp

/-! ### The head tests -/

/-- The cells charged to the ordered pair `p` of batch positions: if the cell at `p.2` is
positive, the cells with the head of the cell at `p.1` and the star of the cell at `p.2`. -/
def pairCells (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ} (batch : Fin m → Cell n)
    (p : Fin m × Fin m) : Finset (Cell n) :=
  if batch p.2 ∈ T.B o then
    T.F.filter fun c => T.head c = T.head (batch p.1) ∧ T.star c = T.star (batch p.2)
  else ∅

/-- Every head test of a complete class is charged to an ordered pair of distinct batch
positions. -/
theorem headCells_subset [Inhabited (Cell n)] (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ}
    (batch : Fin m → Cell n) (h : NOf n T.D ≤ (recs batch (T.B o)).length)
    (U : Finset (Fin (NOf n T.D))) :
    headCells T U (firstRecs batch (T.B o) (NOf n T.D))
      ⊆ (Finset.univ : Finset (Fin m)).offDiag.biUnion (pairCells T o batch) := by
  obtain ⟨pos, hinj, hpos⟩ := exists_pos_firstRecs batch (T.B o) (NOf n T.D) h
  intro c hc
  rw [headCells, Finset.mem_filter] at hc
  obtain ⟨hcF, j, _, l, _, hjl, hh, hs⟩ := hc
  rw [Finset.mem_biUnion]
  refine ⟨(pos j, pos l), ?_, ?_⟩
  · rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun hjl' => hjl (hinj hjl')⟩
  · have hB : batch (pos l) ∈ T.B o := by
      rw [hpos l]
      exact firstRecs_mem batch (T.B o) (NOf n T.D) h l
    unfold pairCells
    rw [ite_eq_left hB, Finset.mem_filter, hpos j, hpos l]
    exact ⟨hcF, hh, hs⟩

theorem card_pairCells (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ} (batch : Fin m → Cell n)
    (p : Fin m × Fin m) :
    ((pairCells T o batch p).card : ℝ) = ∑ c ∈ T.F,
      (if T.head c = T.head (batch p.1) then (1 : ℝ) else 0)
        * (if batch p.2 ∈ T.B o ∧ T.star c = T.star (batch p.2) then 1 else 0) := by
  unfold pairCells
  by_cases hb : batch p.2 ∈ T.B o
  · rw [ite_eq_left hb, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : T.head c = T.head (batch p.1) <;>
      by_cases h2 : T.star c = T.star (batch p.2) <;> simp [h1, h2, hb]
  · rw [ite_eq_right hb]
    simp [hb]

theorem sum_head_ind_le (T : Table n) (c : Cell n) :
    (∑ x ∈ T.F, if T.head c = T.head x then (1 : ℝ) else 0) ≤ T.D := by
  rw [Finset.sum_boole]
  have h := T.head_card (T.head c)
  have he : (T.F.filter fun x => T.head c = T.head x) = T.F.filter fun x => T.head x = T.head c :=
    Finset.filter_congr fun x _ => eq_comm
  rw [he]
  exact_mod_cast h

theorem sum_star_ind_le (T : Table n) (o : Fin n → Fin n → Bool) :
    (∑ c ∈ T.F, ∑ y ∈ T.F, if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0)
      ≤ (T.B o).card * T.D := by
  rw [Finset.sum_comm]
  calc ∑ y ∈ T.F, ∑ c ∈ T.F, (if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0)
      ≤ ∑ y ∈ T.F, (if y ∈ T.B o then (T.D : ℝ) else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ T.B o
        · simp only [hy, true_and, ite_true]
          rw [Finset.sum_boole]
          exact_mod_cast T.star_card (T.star y)
        · simp [hy]
    _ = (T.B o).card * T.D := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (T.B_subset o), Finset.sum_const, nsmul_eq_mul]

/-- For two distinct batch positions, the expected number of cells charged to the pair is at
most `(|B|/f) (D²/f)`. -/
theorem E_card_pairCells_le (T : Table n) (o : Fin n → Fin n → Bool) (hF : T.F.Nonempty) (m : ℕ)
    (p : Fin m × Fin m) (hp : p.1 ≠ p.2) :
    (batchDist T hF m).E (fun batch => ((pairCells T o batch p).card : ℝ))
      ≤ (T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by
  have hf : (0 : ℝ) < T.F.card := by exact_mod_cast hF.card_pos
  simp only [card_pairCells]
  rw [Dist.E_sum]
  have hterm : ∀ c ∈ T.F, (batchDist T hF m).E (fun batch =>
        (if T.head c = T.head (batch p.1) then (1 : ℝ) else 0)
          * (if batch p.2 ∈ T.B o ∧ T.star c = T.star (batch p.2) then 1 else 0))
      ≤ (T.D : ℝ) / T.F.card
        * ((∑ y ∈ T.F, if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0) / T.F.card) := by
    intro c _
    have h := Dist.pi_E_mul_of_ne (fun _ : Fin m => Dist.uniformOn T.F hF) hp
      (fun x => if T.head c = T.head x then (1 : ℝ) else 0)
      (fun y => if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0)
    have h' : (batchDist T hF m).E (fun batch =>
        (if T.head c = T.head (batch p.1) then (1 : ℝ) else 0)
          * (if batch p.2 ∈ T.B o ∧ T.star c = T.star (batch p.2) then 1 else 0))
        = (Dist.uniformOn T.F hF).E (fun x => if T.head c = T.head x then (1 : ℝ) else 0)
          * (Dist.uniformOn T.F hF).E
              (fun y => if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0) := h
    rw [h', Dist.uniformOn_E, Dist.uniformOn_E]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · exact div_le_div_of_nonneg_right (sum_head_ind_le T c) hf.le
    · exact div_nonneg (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num) hf.le
  calc ∑ c ∈ T.F, (batchDist T hF m).E (fun batch =>
          (if T.head c = T.head (batch p.1) then (1 : ℝ) else 0)
            * (if batch p.2 ∈ T.B o ∧ T.star c = T.star (batch p.2) then 1 else 0))
      ≤ ∑ c ∈ T.F, (T.D : ℝ) / T.F.card
          * ((∑ y ∈ T.F, if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0) / T.F.card) :=
        Finset.sum_le_sum hterm
    _ = (T.D : ℝ) / (T.F.card : ℝ) ^ 2
          * ∑ c ∈ T.F, ∑ y ∈ T.F, (if y ∈ T.B o ∧ T.star c = T.star y then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        field_simp
    _ ≤ (T.D : ℝ) / (T.F.card : ℝ) ^ 2 * ((T.B o).card * T.D) :=
        mul_le_mul_of_nonneg_left (sum_star_ind_le T o) (by positivity)
    _ = (T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by ring

/-- The expected number of cells charged to the ordered pairs of distinct batch positions. -/
theorem E_sum_pairCells_le (T : Table n) (o : Fin n → Fin n → Bool) (hF : T.F.Nonempty) (m : ℕ) :
    (batchDist T hF m).E (fun batch =>
        ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, ((pairCells T o batch p).card : ℝ))
      ≤ (m : ℝ) ^ 2 * (T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by
  rw [Dist.E_sum]
  have hcard : (((Finset.univ : Finset (Fin m)).offDiag.card : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h : (Finset.univ : Finset (Fin m)).offDiag.card ≤ m ^ 2 := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
      exact Nat.sub_le _ _
    exact_mod_cast h
  calc ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
          (batchDist T hF m).E (fun batch => ((pairCells T o batch p).card : ℝ))
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m)).offDiag,
          ((T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2) :=
        Finset.sum_le_sum fun p hp =>
          E_card_pairCells_le T o hF m p (Finset.mem_offDiag.mp hp).2.2
    _ = ((Finset.univ : Finset (Fin m)).offDiag.card : ℝ)
          * ((T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ 2 * ((T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (m : ℝ) ^ 2 * (T.B o).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by ring

/-! ### The cost -/

/-- The comparisons of training, bounded pointwise: the batch, the flags of the record stars of
a complete class, and the cells charged to pairs of batch positions. -/
theorem trainComps_le [Inhabited (Cell n)] (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool)
    (pilots : Copy n → Bool) (batch : Fin m → Cell n) :
    (trainComps T m o pilots batch : ℝ) ≤
      m + (if NOf n T.D ≤ (recs batch (T.B o)).length then
            ((flagCells T pilots (firstRecs batch (T.B o) (NOf n T.D))).card : ℝ) else 0)
        + ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, ((pairCells T o batch p).card : ℝ) := by
  rw [trainComps_eq]
  have h1 : ((batchCells T batch).card : ℝ) ≤ m := by exact_mod_cast card_batchCells_le T batch
  have h3 : (0 : ℝ) ≤ ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
      ((pairCells T o batch p).card : ℝ) := Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  by_cases h : NOf n T.D ≤ (recs batch (T.B o)).length
  · rw [ite_eq_left h, ite_eq_left h]
    have h2 : ((headCells T (unflagged T o pilots (firstRecs batch (T.B o) (NOf n T.D)))
        (firstRecs batch (T.B o) (NOf n T.D))).card : ℝ)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, ((pairCells T o batch p).card : ℝ) := by
      have := (Finset.card_le_card (headCells_subset T o batch h
        (unflagged T o pilots (firstRecs batch (T.B o) (NOf n T.D))))).trans
        Finset.card_biUnion_le
      exact_mod_cast this
    push_cast
    linarith
  · rw [ite_eq_right h, ite_eq_right h]
    push_cast
    linarith

/-- **Field `cost` of `TrainSpec`.** -/
theorem train_cost : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)), T.F.Nonempty →
    (train T m).cost (ord π)
      ≤ (1 + h0) * m + (m : ℝ) ^ 2 * (T.B (ord π)).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by
  intro T m π hF
  have : Inhabited (Cell n) := cellInh (T.n_pos hF)
  rw [train_cost_eq T m (ord π) hF]
  -- the flags, in expectation over the pilots, for a fixed batch
  have hflag : ∀ batch : Fin m → Cell n,
      (pilotsDist T).E (fun pilots =>
        if NOf n T.D ≤ (recs batch (T.B (ord π))).length then
          ((flagCells T pilots (firstRecs batch (T.B (ord π)) (NOf n T.D))).card : ℝ) else 0)
        ≤ h0 * m := by
    intro batch
    by_cases h : NOf n T.D ≤ (recs batch (T.B (ord π))).length
    · simp only [ite_eq_left h]
      have h1 := E_card_flagCells_le T (firstRecs batch (T.B (ord π)) (NOf n T.D))
      have h2 : (NOf n T.D : ℝ) ≤ m := by
        exact_mod_cast h.trans (length_recs_le batch (T.B (ord π)))
      have h3 : (0 : ℝ) ≤ h0 := Nat.cast_nonneg _
      nlinarith
    · simp only [ite_eq_right h, Dist.E_const]
      positivity
  calc (pilotsDist T).E (fun pilots => (batchDist T hF m).E fun batch =>
          (trainComps T m (ord π) pilots batch : ℝ))
      ≤ (pilotsDist T).E (fun pilots => (batchDist T hF m).E fun batch =>
          m + (if NOf n T.D ≤ (recs batch (T.B (ord π))).length then
              ((flagCells T pilots (firstRecs batch (T.B (ord π)) (NOf n T.D))).card : ℝ) else 0)
            + ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
                ((pairCells T (ord π) batch p).card : ℝ)) :=
        Dist.E_mono' _ fun pilots => Dist.E_mono' _ fun batch =>
          trainComps_le T m (ord π) pilots batch
    _ = m + (batchDist T hF m).E (fun batch => (pilotsDist T).E fun pilots =>
            if NOf n T.D ≤ (recs batch (T.B (ord π))).length then
              ((flagCells T pilots (firstRecs batch (T.B (ord π)) (NOf n T.D))).card : ℝ) else 0)
          + (batchDist T hF m).E (fun batch =>
              ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
                ((pairCells T (ord π) batch p).card : ℝ)) := by
        simp only [Dist.E_add, Dist.E_const]
        rw [Dist.E_E_comm (pilotsDist T) (batchDist T hF m)]
    _ ≤ m + h0 * m
          + (m : ℝ) ^ 2 * (T.B (ord π)).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by
        have h1 := Dist.E_le_of_forall_le (batchDist T hF m) (fun batch _ => hflag batch)
        have h2 := E_sum_pairCells_le T (ord π) hF m
        linarith
    _ = (1 + h0) * m
          + (m : ℝ) ^ 2 * (T.B (ord π)).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2 := by ring

end GenSort
