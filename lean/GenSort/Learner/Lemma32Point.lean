import GenSort.Learner.Lemma32Sys

/-!
# Lemma 3.2, part 3: the wrong weight of the votes, for fixed outcomes of all random choices

For a fitted order `P`, outputs `outs` of the trainings and marks `mM`, `mF` of the two systems,
`L32.wrongWt_point` bounds the wrong weight of the votes by

* `D_P` (minus the light weight of the positive cells, which `D_P` counts as well),
* per class, a heavy term `t_i · hv0` and a light term `a_i · lt0` that depend only on the
  training of the class,
* for each of the two systems, the positive cells whose group is ideally marked but was left
  unmarked (weight `t_i`), and the weight of the marked groups that are not ideally marked.
-/

namespace GenSort

namespace L32

variable {n : ℕ} {c : Round n} {G : SimpleGraph (Fin n)} {tab : Finset (Cell n) → Table n}
  {P : Equiv.Perm (Fin n)} {outs : Fin c.K → TrainOut n}

section Defs

variable (c : Round n) (tab : Finset (Cell n) → Table n) (π P : Equiv.Perm (Fin n))

open Classical in
/-- The cells of the marked left copies of class `i`. -/
noncomputable def mkCells (i : ℕ) (out : TrainOut n) : Finset (Cell n) :=
  (c.T tab P i).F.filter fun cell =>
    (c.T tab P i).marked (ord π) out.ret ((c.T tab P i).head cell)

open Classical in
/-- The cells of the flagged stars of class `i`. -/
noncomputable def flCells (i : ℕ) (out : TrainOut n) : Finset (Cell n) :=
  (c.T tab P i).F.filter fun cell =>
    (c.T tab P i).flagged (ord π) out.pilots ((c.T tab P i).star cell)

open Classical in
/-- The positive cells of class `i` that the training alone gives up: those outside the ideal
correction in a treated complete class, and all of them in the other classes. -/
noncomputable def hv0 (i : ℕ) (out : TrainOut n) : ℝ :=
  if c.treated tab P i ∧ out.complete = true then
    (((c.T tab P i).B (ord π) \ (c.T tab P i).cstar (ord π) out).card : ℝ)
  else ((c.Bc π P i).card : ℝ)

open Classical in
/-- The cells of class `i` that the ideal correction flips: none unless the class is treated and
complete. -/
noncomputable def lt0 (i : ℕ) (out : TrainOut n) : ℝ :=
  if c.treated tab P i ∧ out.complete = true then
    (out.rankFlip.card : ℝ) + (mkCells c tab π P i out).card + (flCells c tab π P i out).card
  else 0

theorem hv0_nonneg (i : ℕ) (out : TrainOut n) : 0 ≤ hv0 c tab π P i out := by
  unfold hv0
  split_ifs <;> positivity

theorem lt0_nonneg (i : ℕ) (out : TrainOut n) : 0 ≤ lt0 c tab π P i out := by
  unfold lt0
  split_ifs <;> positivity

end Defs

theorem mem_missed {Grp Nd : Type} {sys : VSys n Grp Nd} {o : Fin n → Fin n → Bool}
    {mk : Grp → Bool} {i : Fin sys.K} {cell : Cell n} :
    cell ∈ missed sys o mk i ↔
      cell ∈ sys.B o i ∧ sys.ideal o (sys.grp i cell) ∧ mk (sys.grp i cell) = false := by
  classical
  simp [missed]

theorem flip_pos {mM mF : c.GN → Bool} {i : Fin c.K} (h : c.active tab P outs i) :
    c.flip tab P outs mM mF i = (outs i).rankFlip
      ∪ ((c.Fc P i).filter fun cell => mM (i, (c.T tab P i).head cell) = true)
      ∪ ((c.Fc P i).filter fun cell => mF (i, (c.T tab P i).star cell) = true) := by
  classical
  simp only [Round.flip]
  rw [ite_eq_left h]

theorem flip_neg {mM mF : c.GN → Bool} {i : Fin c.K} (h : ¬ c.active tab P outs i) :
    c.flip tab P outs mM mF i = ∅ := by
  classical
  simp only [Round.flip]
  rw [ite_eq_right h]

/-! ### Heavy part: a positive cell that is not flipped -/

/-- In an active class, a positive cell that is not flipped lies outside the ideal correction, or
at a marked left copy that `M` left unmarked, or at a flagged star that `F` left unmarked. -/
theorem heavy_class (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (π : Equiv.Perm (Fin n))
    (mM mF : c.GN → Bool) (i : Fin c.K) :
    ((c.Bc π P i \ c.flip tab P outs mM mF i).card : ℝ) ≤
      hv0 c tab π P i (outs i) + ((missed (c.sysM tab P outs) (ord π) mM i).card : ℝ)
        + ((missed (c.sysF tab P outs) (ord π) mF i).card : ℝ) := by
  classical
  by_cases hact : c.active tab P outs i
  · have hT := treated_facts htab hInv hact.1
    have hhv : hv0 c tab π P i (outs i) =
        (((c.T tab P i).B (ord π) \ (c.T tab P i).cstar (ord π) (outs i)).card : ℝ) := by
      unfold hv0
      exact ite_eq_left hact
    rw [hhv]
    have hsub : c.Bc π P i \ c.flip tab P outs mM mF i ⊆
        ((c.T tab P i).B (ord π) \ (c.T tab P i).cstar (ord π) (outs i))
          ∪ missed (c.sysM tab P outs) (ord π) mM i
          ∪ missed (c.sysF tab P outs) (ord π) mF i := by
      intro cell hcell
      rw [Finset.mem_sdiff, flip_pos hact] at hcell
      obtain ⟨hB, hnf⟩ := hcell
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnf
      obtain ⟨⟨hrf, hM⟩, hF⟩ := hnf
      have hFc : cell ∈ c.Fc P i := (Finset.mem_filter.1 hB).1
      by_cases hcs : cell ∈ (c.T tab P i).cstar (ord π) (outs i)
      · have hcs' := hcs
        unfold Table.cstar at hcs'
        rw [Finset.mem_filter] at hcs'
        rcases hcs'.2 with hfl | hmk | hr
        · refine Finset.mem_union_right _ (mem_missed.2 ⟨hB, ?_, ?_⟩)
          · exact (sysF_ideal_iff (ord π) _).2 ⟨hact, hfl⟩
          · exact Bool.eq_false_iff.2 (hF hFc)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (mem_missed.2 ⟨hB, ?_, ?_⟩))
          · exact (sysM_ideal_iff (ord π) _).2 ⟨hact, hmk⟩
          · exact Bool.eq_false_iff.2 (hM hFc)
        · exact absurd hr hrf
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, hcs⟩))
        rw [hT.B_eq]
        exact hB
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  · have hhv : hv0 c tab π P i (outs i) = ((c.Bc π P i).card : ℝ) := by
      unfold hv0
      exact ite_eq_right hact
    rw [hhv, flip_neg hact, Finset.sdiff_empty]
    have h1 : (0 : ℝ) ≤ ((missed (c.sysM tab P outs) (ord π) mM i).card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((missed (c.sysF tab P outs) (ord π) mF i).card : ℝ) := Nat.cast_nonneg _
    linarith

/-! ### Light part: a negative cell that is flipped -/

/-- The cells of the marked groups: those of the ideally marked groups, and the weight of the
marked groups that are not ideally marked. -/
theorem marked_cells_le {α β : Type} [Fintype β] [DecidableEq β] [DecidableEq α] (F : Finset α)
    (hd : α → β) (mk : β → Bool) (ideal : β → Prop) [DecidablePred ideal] (a : ℕ) :
    (a : ℝ) * ((F.filter fun cell => mk (hd cell) = true).card : ℝ) ≤
      a * ((F.filter fun cell => ideal (hd cell)).card : ℝ)
        + ∑ x : β, (if mk x = true ∧ ¬ ideal x then
            ((a * (F.filter fun cell => hd cell = x).card : ℕ) : ℝ) else 0) := by
  rw [sum_fiber_ite F hd (fun x => mk x = true ∧ ¬ ideal x) a, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg a)
  have hsub : (F.filter fun cell => mk (hd cell) = true) ⊆
      (F.filter fun cell => ideal (hd cell))
        ∪ (F.filter fun cell => mk (hd cell) = true ∧ ¬ ideal (hd cell)) := by
    intro cell hcell
    rw [Finset.mem_filter] at hcell
    by_cases hi : ideal (hd cell)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hcell.1, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hcell.1, hcell.2, hi⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast h1

open Classical in
/-- The part of `lightWrong` that belongs to class `i`, for the mark system. -/
noncomputable def lwM (c : Round n) (tab : Finset (Cell n) → Table n) (π P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) (mM : c.GN → Bool) (i : Fin c.K) : ℝ :=
  ∑ x : Copy n, if mM (i, x) = true ∧ ¬ (c.sysM tab P outs).ideal (ord π) (i, x) then
    ((c.sysM tab P outs).lw (i, x) : ℝ) else 0

open Classical in
/-- The part of `lightWrong` that belongs to class `i`, for the flag system. -/
noncomputable def lwF (c : Round n) (tab : Finset (Cell n) → Table n) (π P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) (mF : c.GN → Bool) (i : Fin c.K) : ℝ :=
  ∑ v : Copy n, if mF (i, v) = true ∧ ¬ (c.sysF tab P outs).ideal (ord π) (i, v) then
    ((c.sysF tab P outs).lw (i, v) : ℝ) else 0

theorem lwM_nonneg (π : Equiv.Perm (Fin n)) (mM : c.GN → Bool) (i : Fin c.K) :
    0 ≤ lwM c tab π P outs mM i := by
  unfold lwM
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

theorem lwF_nonneg (π : Equiv.Perm (Fin n)) (mF : c.GN → Bool) (i : Fin c.K) :
    0 ≤ lwF c tab π P outs mF i := by
  unfold lwF
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

theorem sum_lwM (π : Equiv.Perm (Fin n)) (mM : c.GN → Bool) :
    ∑ i : Fin c.K, lwM c tab π P outs mM i = lightWrong (c.sysM tab P outs) (ord π) mM := by
  unfold lwM lightWrong
  rw [Fintype.sum_prod_type]

theorem sum_lwF (π : Equiv.Perm (Fin n)) (mF : c.GN → Bool) :
    ∑ i : Fin c.K, lwF c tab π P outs mF i = lightWrong (c.sysF tab P outs) (ord π) mF := by
  unfold lwF lightWrong
  rw [Fintype.sum_prod_type]

/-- The cells of the left copies marked by `M`, in an active class. -/
theorem light_M {i : Fin c.K} (hact : c.active tab P outs i) (hT : TreatedFacts c tab P i)
    (π : Equiv.Perm (Fin n)) (mM : c.GN → Bool) :
    (c.aN i : ℝ) * (((c.Fc P i).filter fun cell =>
        mM (i, (c.T tab P i).head cell) = true).card : ℝ) ≤
      c.aN i * ((mkCells c tab π P i (outs i)).card : ℝ) + lwM c tab π P outs mM i := by
  classical
  have h := marked_cells_le (c.T tab P i).F (c.T tab P i).head (fun x => mM (i, x))
    (fun x => (c.sysM tab P outs).ideal (ord π) (i, x)) (c.aN i)
  have e1 : ((c.T tab P i).F.filter fun cell =>
      (c.sysM tab P outs).ideal (ord π) (i, (c.T tab P i).head cell))
      = mkCells c tab π P i (outs i) := by
    unfold mkCells
    refine Finset.filter_congr fun cell _ => ?_
    rw [sysM_ideal_iff]
    exact and_iff_right hact
  have e2 : (∑ x : Copy n, (if mM (i, x) = true ∧ ¬ (c.sysM tab P outs).ideal (ord π) (i, x) then
      ((c.aN i * ((c.T tab P i).F.filter fun cell => (c.T tab P i).head cell = x).card : ℕ) : ℝ)
      else 0)) = lwM c tab π P outs mM i := by
    unfold lwM
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sysM_lw]
  rw [e1, e2, hT.F_eq] at h
  exact h

/-- The cells of the stars marked by `F`, in an active class. -/
theorem light_F {i : Fin c.K} (hact : c.active tab P outs i) (hT : TreatedFacts c tab P i)
    (π : Equiv.Perm (Fin n)) (mF : c.GN → Bool) :
    (c.aN i : ℝ) * (((c.Fc P i).filter fun cell =>
        mF (i, (c.T tab P i).star cell) = true).card : ℝ) ≤
      c.aN i * ((flCells c tab π P i (outs i)).card : ℝ) + lwF c tab π P outs mF i := by
  classical
  have h := marked_cells_le (c.T tab P i).F (c.T tab P i).star (fun v => mF (i, v))
    (fun v => (c.sysF tab P outs).ideal (ord π) (i, v)) (c.aN i)
  have e1 : ((c.T tab P i).F.filter fun cell =>
      (c.sysF tab P outs).ideal (ord π) (i, (c.T tab P i).star cell))
      = flCells c tab π P i (outs i) := by
    unfold flCells
    refine Finset.filter_congr fun cell _ => ?_
    rw [sysF_ideal_iff]
    exact and_iff_right hact
  have e2 : (∑ v : Copy n, (if mF (i, v) = true ∧ ¬ (c.sysF tab P outs).ideal (ord π) (i, v) then
      ((c.aN i * ((c.T tab P i).F.filter fun cell => (c.T tab P i).star cell = v).card : ℕ) : ℝ)
      else 0)) = lwF c tab π P outs mF i := by
    unfold lwF
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sysF_lw]
  rw [e1, e2, hT.F_eq] at h
  exact h

/-- A flipped cell is flipped by the rank correction, or lies at a marked left copy or a flagged
star, or in a group that was marked without being ideally marked. -/
theorem light_class (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π : Equiv.Perm (Fin n)) (mM mF : c.GN → Bool) (i : Fin c.K) :
    c.aR i * ((c.flip tab P outs mM mF i \ c.Bc π P i).card : ℝ) ≤
      c.aR i * lt0 c tab π P i (outs i) + c.kap * lwM c tab π P outs mM i
        + c.kap * lwF c tab π P outs mF i := by
  classical
  have hk := c.kap_pos
  by_cases hact : c.active tab P outs i
  · have hT := treated_facts htab hInv hact.1
    have ha : c.aR i = c.aN i * c.kap := c.aR_eq_aN_mul_kap hj i.2
    have hlt : lt0 c tab π P i (outs i) = ((outs i).rankFlip.card : ℝ)
        + (mkCells c tab π P i (outs i)).card + (flCells c tab π P i (outs i)).card := by
      unfold lt0
      exact ite_eq_left hact
    have h1 : ((c.flip tab P outs mM mF i \ c.Bc π P i).card : ℝ) ≤
        ((outs i).rankFlip.card : ℝ)
          + (((c.Fc P i).filter fun cell => mM (i, (c.T tab P i).head cell) = true).card : ℝ)
          + (((c.Fc P i).filter fun cell => mF (i, (c.T tab P i).star cell) = true).card : ℝ) := by
      have h2 : (c.flip tab P outs mM mF i \ c.Bc π P i).card ≤
          (c.flip tab P outs mM mF i).card := Finset.card_le_card Finset.sdiff_subset
      have h3 : (c.flip tab P outs mM mF i).card ≤ (outs i).rankFlip.card
          + ((c.Fc P i).filter fun cell => mM (i, (c.T tab P i).head cell) = true).card
          + ((c.Fc P i).filter fun cell => mF (i, (c.T tab P i).star cell) = true).card := by
        rw [flip_pos hact]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast h2.trans h3
    have hM := mul_le_mul_of_nonneg_left (light_M hact hT π mM) hk.le
    have hF := mul_le_mul_of_nonneg_left (light_F hact hT π mF) hk.le
    have h4 := mul_le_mul_of_nonneg_left h1 (c.aR_pos i).le
    rw [hlt, ha]
    rw [ha] at h4
    nlinarith
  · have hlt : lt0 c tab π P i (outs i) = 0 := by
      unfold lt0
      exact ite_eq_right hact
    rw [hlt, flip_neg hact]
    have h1 := mul_nonneg hk.le (lwM_nonneg (tab := tab) (P := P) (outs := outs) π mM i)
    have h2 := mul_nonneg hk.le (lwF_nonneg (tab := tab) (P := P) (outs := outs) π mF i)
    simp only [Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
    linarith

/-! ### The wrong weight, pointwise -/

/-- **The wrong weight of the votes**, for fixed outcomes of the trainings and of the two
validations. -/
theorem wrongWt_point (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) (mM mF : c.GN → Bool) :
    wrongWt π c.J c.j c.st (c.votes P (c.flip tab P outs mM mF)) ≤
      c.DP π P - ∑ i : Fin c.K, c.aR i * (c.Bc π P i).card
        + ∑ i : Fin c.K, (c.tR i * hv0 c tab π P i (outs i) + c.aR i * lt0 c tab π P i (outs i))
        + (∑ i : Fin c.K, c.tR i * ((missed (c.sysM tab P outs) (ord π) mM i).card : ℝ)
            + c.kap * lightWrong (c.sysM tab P outs) (ord π) mM)
        + (∑ i : Fin c.K, c.tR i * ((missed (c.sysF tab P outs) (ord π) mF i).card : ℝ)
            + c.kap * lightWrong (c.sysF tab P outs) (ord π) mF) := by
  have h0 := Round.wrongWt_votes_le hInv π P (c.flip tab P outs mM mF)
  have hH : ∑ i : Fin c.K, c.tR i * ((c.Bc π P i \ c.flip tab P outs mM mF i).card : ℝ) ≤
      ∑ i : Fin c.K, c.tR i * hv0 c tab π P i (outs i)
        + ∑ i : Fin c.K, c.tR i * ((missed (c.sysM tab P outs) (ord π) mM i).card : ℝ)
        + ∑ i : Fin c.K, c.tR i * ((missed (c.sysF tab P outs) (ord π) mF i).card : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (heavy_class (P := P) (outs := outs) htab hInv π mM mF i) (c.tR_pos i).le
    linarith
  have hL : ∑ i : Fin c.K, c.aR i * ((c.flip tab P outs mM mF i \ c.Bc π P i).card : ℝ) ≤
      ∑ i : Fin c.K, c.aR i * lt0 c tab π P i (outs i)
        + c.kap * lightWrong (c.sysM tab P outs) (ord π) mM
        + c.kap * lightWrong (c.sysF tab P outs) (ord π) mF := by
    rw [← sum_lwM, ← sum_lwF, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => light_class (P := P) (outs := outs) htab hInv hj π mM mF i
  rw [Finset.sum_add_distrib]
  linarith

end L32

end GenSort
