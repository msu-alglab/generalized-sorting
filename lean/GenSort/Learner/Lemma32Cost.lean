import GenSort.Learner.Lemma32Exp

/-!
# Lemma 3.2, part 7: the comparisons of a round (Table 3 of the paper)

* `L32.cost_trainFam_le`: batches, flags of the records and head tests of the trainings.
* `L32.cost_valM_le`, `L32.cost_valF_le`: the two validations (Lemma 6.2), with the lists of the
  mark system (`√t_i D_i q ≤ 2n√t_i/τ`) and of the flag system (`h₀ m_i` in expectation).
* `L32.cost_learnerRound_le`: a round makes at most `K₁ (n + W_j)` comparisons in expectation.
-/

namespace GenSort

namespace L32

variable {n : ℕ} {c : Round n} {G : SimpleGraph (Fin n)} {tab : Finset (Cell n) → Table n}
  {fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n))}
  {train : Table n → ℕ → Alg (Fin n) (TrainOut n)}
  {validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
    VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)}
  {P : Equiv.Perm (Fin n)} {outs : Fin c.K → TrainOut n}

/-! ### Unfolding the cost -/

theorem afterFit_cost (c : Round n) (tab : Finset (Cell n) → Table n)
    (train : Table n → ℕ → Alg (Fin n) (TrainOut n))
    (validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)) (P : Equiv.Perm (Fin n))
    (o : Fin n → Fin n → Bool) :
    (c.afterFit tab train validate P).cost o =
      ∑ i : Fin c.K, (trainFam c tab train P i).cost o
        + (Alg.piFin c.K (trainFam c tab train P)).E o fun outs =>
            (validate c.GN c.GN (c.sysM tab P outs) hPeers).cost o
              + (validate c.GN c.GN (c.sysF tab P outs) hPeers).cost o := by
  rw [afterFit_eq, Alg.cost_bind, Alg.cost_piFin]
  simp only [Alg.cost_bind, Alg.cost_pure, Alg.E_const, add_zero]

/-! ### The trainings -/

/-- Training batches, flags of the training records and head tests of one class. -/
theorem cost_trainFam_le (htrain : TrainSpec train) (htab : TabSpec tab)
    (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n)) (i : Fin c.K) :
    (trainFam c tab train P i).cost (ord π) ≤
      (1 + h0) * (n * Real.sqrt (c.tR i)) + c.tR i * (c.Bc π P i).card := by
  have hs0 : 0 ≤ Real.sqrt (c.tR i) := Real.sqrt_nonneg _
  by_cases ht : c.treated tab P i
  · rw [trainFam_pos ht]
    have hT := treated_facts htab hInv ht
    have hne : (c.T tab P i).F.Nonempty := by rw [hT.F_eq]; exact hT.ne
    have h := htrain.cost (c.T tab P i) (c.mB tab P i) π hne
    rw [hT.B_eq, hT.F_eq] at h
    have h1 := headtest_le (b := (c.Bc π P i).card) hT.D_pos hT.f_pos (mB_le c tab P i)
    rw [Real.mul_self_sqrt (c.tR_pos i).le] at h1
    have h2 := mul_le_mul_of_nonneg_left hT.mB_le_n (by positivity : (0 : ℝ) ≤ 1 + (h0 : ℝ))
    linarith
  · rw [trainFam_neg ht, Alg.cost_pure]
    have h1 : (0 : ℝ) ≤ (1 + h0) * (n * Real.sqrt (c.tR i)) := by positivity
    have h2 : 0 ≤ c.tR i * (c.Bc π P i).card :=
      mul_nonneg (c.tR_pos i).le (Nat.cast_nonneg _)
    linarith

/-! ### The lists of the mark system -/

theorem card_sysM_S_le (i : Fin c.K) (x : Copy n) :
    ((c.sysM tab P outs).S (i, x)).card ≤
      ((outs i).ret.toFinset.filter fun v => x ∈ (c.T tab P i).N v).card := by
  classical
  have hsub : (c.sysM tab P outs).S (i, x) ⊆
      ((outs i).ret.toFinset.filter fun v => x ∈ (c.T tab P i).N v).image
        fun v => ((i, v) : c.GN) := by
    intro ν hν
    obtain ⟨-, v, hv, hN, rfl⟩ := mem_sysM_S.1 hν
    exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, hN⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The left copies of the heads of a star have at most `D²` cells. -/
theorem card_filter_head_mem_N_le (T : Table n) (v : Copy n) :
    (T.F.filter fun cell => T.head cell ∈ T.N v).card ≤ T.D * T.D := by
  classical
  have hsub : (T.F.filter fun cell => T.head cell ∈ T.N v) ⊆
      (T.N v).biUnion fun x => T.F.filter fun cell => T.head cell = x := by
    intro cell hcell
    rw [Finset.mem_filter] at hcell
    exact Finset.mem_biUnion.2 ⟨T.head cell, hcell.2, Finset.mem_filter.2 ⟨hcell.1, rfl⟩⟩
  calc (T.F.filter fun cell => T.head cell ∈ T.N v).card
      ≤ ((T.N v).biUnion fun x => T.F.filter fun cell => T.head cell = x).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ T.N v, (T.F.filter fun cell => T.head cell = x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ T.N v, T.D := Finset.sum_le_sum fun x _ => T.head_card x
    _ = (T.N v).card * T.D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ T.D * T.D := Nat.mul_le_mul_right _ (card_N_le T v)

/-- Section 7.1: the lists of the left copies of a class have total size at most `ϱ D²`, summed
over the cells. -/
theorem sum_sysM_S_le {i : Fin c.K} (hT : TreatedFacts c tab P i) :
    ∑ cell ∈ c.Fc P i, ((c.sysM tab P outs).S (i, (c.T tab P i).head cell)).card ≤
      (outs i).ret.length * ((c.T tab P i).D * (c.T tab P i).D) := by
  classical
  rw [← hT.F_eq]
  calc ∑ cell ∈ (c.T tab P i).F, ((c.sysM tab P outs).S (i, (c.T tab P i).head cell)).card
      ≤ ∑ cell ∈ (c.T tab P i).F, ((outs i).ret.toFinset.filter fun v =>
          (c.T tab P i).head cell ∈ (c.T tab P i).N v).card :=
        Finset.sum_le_sum fun cell _ => card_sysM_S_le i _
    _ = ∑ v ∈ (outs i).ret.toFinset, ((c.T tab P i).F.filter fun cell =>
          (c.T tab P i).head cell ∈ (c.T tab P i).N v).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (r := fun cell v => (c.T tab P i).head cell ∈ (c.T tab P i).N v)
    _ ≤ ∑ _v ∈ (outs i).ret.toFinset, (c.T tab P i).D * (c.T tab P i).D :=
        Finset.sum_le_sum fun v _ => card_filter_head_mem_N_le _ v
    _ = (outs i).ret.toFinset.card * ((c.T tab P i).D * (c.T tab P i).D) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (outs i).ret.length * ((c.T tab P i).D * (c.T tab P i).D) :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- Section 7.1: `(m/f) ϱ D² ≤ √t D ϱ ≤ 2n√t/τ`. -/
theorem listM_term {f D m L n : ℕ} {s x : ℝ} (hs : 0 ≤ s) (hD : 0 < D) (hf : 0 < f)
    (hm : (m : ℝ) ≤ f * s / D) (hx0 : 0 ≤ x) (hx : x ≤ L * (D * D))
    (hL : L * D ≤ 2 * n * tauInv) : (m : ℝ) / f * x ≤ (2 * n * tauInv) * s := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hL' : (L : ℝ) * D ≤ 2 * n * tauInv := by exact_mod_cast hL
  have h1 := batch_div_le hD hf hm
  have h2 : (0 : ℝ) ≤ s / D := by positivity
  calc (m : ℝ) / f * x ≤ s / D * (L * (D * D)) := mul_le_mul h1 hx hx0 h2
    _ = s * (L * D) := by field_simp
    _ ≤ s * (2 * n * tauInv) := mul_le_mul_of_nonneg_left hL' hs
    _ = (2 * n * tauInv) * s := by ring

/-! ### The two validations -/

/-- The batch sizes of a system are at most `n √t_i`. -/
theorem sysM_m_le (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (i : Fin c.K) :
    ((c.sysM tab P outs).m i : ℝ) ≤ n * Real.sqrt (c.tR i) := by
  by_cases hact : c.active tab P outs i
  · rw [sysM_m_pos hact]
    exact (treated_facts htab hInv hact.1).mB_le_n
  · rw [sysM_m_neg hact]
    simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

theorem sysF_m_le (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (i : Fin c.K) :
    ((c.sysF tab P outs).m i : ℝ) ≤ n * Real.sqrt (c.tR i) := by
  by_cases hact : c.active tab P outs i
  · rw [sysF_m_pos hact]
    exact (treated_facts htab hInv hact.1).mB_le_n
  · rw [sysF_m_neg hact]
    simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- **Validation of the marks** (Lemma 6.2 and Section 7.1). -/
theorem cost_valM_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n)
    (hposs : ∀ i : Fin c.K, c.treated tab P i → (outs i).ret.length ≤ qOf n (c.T tab P i).D) :
    (validate c.GN c.GN (c.sysM tab P outs) hPeers).cost (ord π) ≤
      4 * ∑ i : Fin c.K, n * Real.sqrt (c.tR i) + hPeers * n
        + ∑ i : Fin c.K, (2 * n * tauInv) * Real.sqrt (c.tR i) := by
  have h : (validate c.GN c.GN (c.sysM tab P outs) hPeers).cost (ord π) ≤
      4 * ∑ i : Fin c.K, ((c.sysM tab P outs).m i : ℝ) + hPeers * n
        + ∑ i : Fin c.K, ((c.sysM tab P outs).m i : ℝ) / (c.Fc P i).card *
            ∑ cell ∈ c.Fc P i, (((c.sysM tab P outs).S (i, (c.T tab P i).head cell)).card : ℝ) :=
    (hval c.GN c.GN).cost (c.sysM tab P outs) hPeers G.Adj (sysM_WF htab hInv P outs) π
  have h1 : ∑ i : Fin c.K, ((c.sysM tab P outs).m i : ℝ)
      ≤ ∑ i : Fin c.K, n * Real.sqrt (c.tR i) :=
    Finset.sum_le_sum fun i _ => sysM_m_le htab hInv i
  have h2 : ∑ i : Fin c.K, ((c.sysM tab P outs).m i : ℝ) / (c.Fc P i).card *
        ∑ cell ∈ c.Fc P i, (((c.sysM tab P outs).S (i, (c.T tab P i).head cell)).card : ℝ)
      ≤ ∑ i : Fin c.K, (2 * n * tauInv) * Real.sqrt (c.tR i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hs := Real.sqrt_nonneg (c.tR i)
    by_cases hact : c.active tab P outs i
    · have hT := treated_facts htab hInv hact.1
      rw [sysM_m_pos hact]
      have hx : (∑ cell ∈ c.Fc P i,
          (((c.sysM tab P outs).S (i, (c.T tab P i).head cell)).card : ℝ))
          ≤ ((outs i).ret.length : ℝ) * ((c.T tab P i).D * (c.T tab P i).D) := by
        exact_mod_cast sum_sysM_S_le (outs := outs) hT
      have hL : (outs i).ret.length * (c.T tab P i).D ≤ 2 * n * tauInv :=
        calc (outs i).ret.length * (c.T tab P i).D
            ≤ qOf n (c.T tab P i).D * (c.T tab P i).D :=
              Nat.mul_le_mul_right _ (hposs i hact.1)
          _ = (c.T tab P i).D * qOf n (c.T tab P i).D := Nat.mul_comm _ _
          _ ≤ 2 * n * tauInv := mul_qOf_le n _
      exact listM_term hs hT.D_pos hT.f_pos (mB_le c tab P i)
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hx hL
    · rw [sysM_m_neg hact]
      simp only [Nat.cast_zero, zero_div, zero_mul]
      positivity
  linarith

section Lists

variable (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n))

open Classical in
/-- The bound of Lemma 6.2 on the cost of reading the lists of the flag system in class `i`:
`m_i/f_i` times the number of pilots in the stars of the cells. -/
noncomputable def Yc (i : ℕ) (out : TrainOut n) : ℝ :=
  if c.treated tab P i then
    (c.mB tab P i : ℝ) / (c.Fc P i).card * ∑ cell ∈ (c.T tab P i).F,
      ((((c.T tab P i).N ((c.T tab P i).star cell)).filter fun x => out.pilots x = true).card : ℝ)
  else 0

theorem Yc_nonneg (i : ℕ) (out : TrainOut n) : 0 ≤ Yc c tab P i out := by
  unfold Yc
  split_ifs
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact le_rfl

end Lists

theorem card_sysF_S_le (i : Fin c.K) (v : Copy n) :
    ((c.sysF tab P outs).S (i, v)).card ≤
      (((c.T tab P i).N v).filter fun x => (outs i).pilots x = true).card := by
  classical
  have hsub : (c.sysF tab P outs).S (i, v) ⊆
      (((c.T tab P i).N v).filter fun x => (outs i).pilots x = true).image
        fun x => ((i, x) : c.GN) := by
    intro ν hν
    obtain ⟨-, x, hN, hp, rfl⟩ := mem_sysF_S.1 hν
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hN, hp⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Validation of the flags** (Lemma 6.2 and Section 7.1). -/
theorem cost_valF_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) :
    (validate c.GN c.GN (c.sysF tab P outs) hPeers).cost (ord π) ≤
      4 * ∑ i : Fin c.K, n * Real.sqrt (c.tR i) + hPeers * n
        + ∑ i : Fin c.K, Yc c tab P i (outs i) := by
  have h : (validate c.GN c.GN (c.sysF tab P outs) hPeers).cost (ord π) ≤
      4 * ∑ i : Fin c.K, ((c.sysF tab P outs).m i : ℝ) + hPeers * n
        + ∑ i : Fin c.K, ((c.sysF tab P outs).m i : ℝ) / (c.Fc P i).card *
            ∑ cell ∈ c.Fc P i, (((c.sysF tab P outs).S (i, (c.T tab P i).star cell)).card : ℝ) :=
    (hval c.GN c.GN).cost (c.sysF tab P outs) hPeers G.Adj (sysF_WF htab hInv P outs) π
  have h1 : ∑ i : Fin c.K, ((c.sysF tab P outs).m i : ℝ)
      ≤ ∑ i : Fin c.K, n * Real.sqrt (c.tR i) :=
    Finset.sum_le_sum fun i _ => sysF_m_le htab hInv i
  have h2 : ∑ i : Fin c.K, ((c.sysF tab P outs).m i : ℝ) / (c.Fc P i).card *
        ∑ cell ∈ c.Fc P i, (((c.sysF tab P outs).S (i, (c.T tab P i).star cell)).card : ℝ)
      ≤ ∑ i : Fin c.K, Yc c tab P i (outs i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hact : c.active tab P outs i
    · have hT := treated_facts htab hInv hact.1
      have hY : Yc c tab P i (outs i) = (c.mB tab P i : ℝ) / (c.Fc P i).card *
          ∑ cell ∈ (c.T tab P i).F, ((((c.T tab P i).N ((c.T tab P i).star cell)).filter
            fun x => (outs i).pilots x = true).card : ℝ) := by
        unfold Yc
        exact ite_eq_left hact.1
      rw [sysF_m_pos hact, hY, hT.F_eq]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun cell _ => by exact_mod_cast card_sysF_S_le i _
    · rw [sysF_m_neg hact]
      simp only [Nat.cast_zero, zero_div, zero_mul]
      exact Yc_nonneg c tab P i (outs i)
  linarith

/-- Section 7.1: the lists of the flag system cost at most `h₀ m_i` in expectation. -/
theorem E_Yc_le (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j)
    (π P : Equiv.Perm (Fin n)) (i : Fin c.K) :
    (trainFam c tab train P i).E (ord π) (Yc c tab P i) ≤ h0 * (n * Real.sqrt (c.tR i)) := by
  have hs0 : 0 ≤ Real.sqrt (c.tR i) := Real.sqrt_nonneg _
  have hh0 : (0 : ℝ) ≤ (h0 : ℝ) := Nat.cast_nonneg _
  by_cases ht : c.treated tab P i
  · have hT := treated_facts htab hInv ht
    rw [trainFam_pos ht]
    have hY : Yc c tab P i = fun out => (c.mB tab P i : ℝ) / (c.Fc P i).card *
        ∑ cell ∈ (c.T tab P i).F, ((((c.T tab P i).N ((c.T tab P i).star cell)).filter
          fun x => out.pilots x = true).card : ℝ) := by
      funext out
      unfold Yc
      exact ite_eq_left ht
    rw [hY, Alg.E_const_mul]
    have e := htrain.pilots_in_stars (c.T tab P i) (c.mB tab P i) π
    rw [hT.F_eq] at e
    have hf : (0 : ℝ) < ((c.Fc P i).card : ℝ) := by exact_mod_cast hT.f_pos
    have h1 := mul_le_mul_of_nonneg_left e
      (div_nonneg (Nat.cast_nonneg (c.mB tab P i)) hf.le)
    have h2 : (c.mB tab P i : ℝ) / (c.Fc P i).card * ((c.Fc P i).card * h0)
        = h0 * (c.mB tab P i : ℝ) := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left hT.mB_le_n hh0
    rw [hT.F_eq]
    linarith
  · rw [trainFam_neg ht, Alg.E_pure]
    have hY : Yc c tab P i dummyOut = 0 := by
      unfold Yc
      exact ite_eq_right ht
    rw [hY]
    positivity

/-! ### The whole round -/

/-- The comparisons of a round after the fit: at most `W_j + (2h + (9 + 2h₀ + 2/τ) Γ) n`. -/
theorem cost_afterFit_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π P : Equiv.Perm (Fin n)) :
    (c.afterFit tab train validate P).cost (ord π) ≤
      pot π c.J c.j c.st + (9 * (9 + 2 * h0 + 2 * tauInv) + 2 * hPeers : ℝ) * n := by
  rw [afterFit_cost]
  set R : ℝ := ∑ i : Fin c.K, Real.sqrt (c.tR i) with hR
  have hRn : ∑ i : Fin c.K, (n : ℝ) * Real.sqrt (c.tR i) = n * R := by
    rw [hR, Finset.mul_sum]
  -- the trainings
  have hT : ∑ i : Fin c.K, (trainFam c tab train P i).cost (ord π)
      ≤ (1 + h0) * (n * R) + ∑ i : Fin c.K, c.tR i * (c.Bc π P i).card := by
    calc ∑ i : Fin c.K, (trainFam c tab train P i).cost (ord π)
        ≤ ∑ i : Fin c.K, ((1 + h0) * (n * Real.sqrt (c.tR i))
            + c.tR i * (c.Bc π P i).card) :=
          Finset.sum_le_sum fun i _ => cost_trainFam_le htrain htab hInv π P i
      _ = (1 + h0) * (n * R) + ∑ i : Fin c.K, c.tR i * (c.Bc π P i).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hRn]
  -- the validations
  set cst : ℝ := 8 * (n * R) + 2 * (hPeers * n) + (2 * n * tauInv) * R with hcst
  have hV1 : (Alg.piFin c.K (trainFam c tab train P)).E (ord π) (fun outs =>
        (validate c.GN c.GN (c.sysM tab P outs) hPeers).cost (ord π)
          + (validate c.GN c.GN (c.sysF tab P outs) hPeers).cost (ord π))
      ≤ (Alg.piFin c.K (trainFam c tab train P)).E (ord π)
          (fun outs => cst + ∑ i : Fin c.K, Yc c tab P i (outs i)) := by
    refine Alg.E_mono _ _ fun outs houts => ?_
    have h1 := cost_valM_le hval htab hInv π P outs (poss_of_mem htrain π P houts)
    have h2 := cost_valF_le hval htab hInv π P outs
    have h3 : ∑ i : Fin c.K, (2 * (n : ℝ) * tauInv) * Real.sqrt (c.tR i)
        = (2 * n * tauInv) * R := by
      rw [hR, Finset.mul_sum]
    rw [hRn] at h1 h2
    rw [h3] at h1
    linarith
  have hV2 : (Alg.piFin c.K (trainFam c tab train P)).E (ord π)
        (fun outs => cst + ∑ i : Fin c.K, Yc c tab P i (outs i))
      = cst + ∑ i : Fin c.K, (trainFam c tab train P i).E (ord π) (Yc c tab P i) := by
    rw [Alg.E_add (ord π) _ (fun _ => cst)
      (fun outs : Fin c.K → TrainOut n => ∑ i : Fin c.K, Yc c tab P i (outs i)), Alg.E_const,
      Alg.E_piFin_sum]
  have hV3 : ∑ i : Fin c.K, (trainFam c tab train P i).E (ord π) (Yc c tab P i)
      ≤ h0 * (n * R) := by
    calc ∑ i : Fin c.K, (trainFam c tab train P i).E (ord π) (Yc c tab P i)
        ≤ ∑ i : Fin c.K, (h0 : ℝ) * (n * Real.sqrt (c.tR i)) :=
          Finset.sum_le_sum fun i _ => E_Yc_le htrain htab hInv π P i
      _ = h0 * (n * R) := by rw [← Finset.mul_sum, hRn]
  have hZ := Round.sum_tR_Bc_le hInv π P
  have hR9 : R ≤ 9 := (c.sum_sqrt_tR_le hj).trans Round.Gam_le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hh0 : (0 : ℝ) ≤ (h0 : ℝ) := Nat.cast_nonneg _
  have hnR : (n : ℝ) * R ≤ n * 9 := mul_le_mul_of_nonneg_left hR9 hn0
  have p1 : (1 + (h0 : ℝ)) * (n * R) ≤ (1 + h0) * (n * 9) :=
    mul_le_mul_of_nonneg_left hnR (by positivity)
  have p2 : (h0 : ℝ) * (n * R) ≤ h0 * (n * 9) := mul_le_mul_of_nonneg_left hnR hh0
  have p3 : (2 * (n : ℝ) * tauInv) * R ≤ (2 * n * tauInv) * 9 :=
    mul_le_mul_of_nonneg_left hR9 (by positivity)
  rw [hcst] at hV2
  linarith

/-- The constant `K₁` of Lemma 3.2. -/
noncomputable def K1 : ℝ := Cfit + 9 * (9 + 2 * h0 + 2 * tauInv) + 2 * hPeers + 1

theorem K1_nonneg : 0 ≤ K1 := by
  unfold K1
  positivity

/-- **Lemma 3.2, the comparisons**: a round of the learner makes at most `K₁ (n + W_j)`
comparisons in expectation. -/
theorem cost_learnerRound_le (hfit : FitSpec fit)
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π : Equiv.Perm (Fin n)) :
    (c.learnerRound tab fit train validate).cost (ord π)
      ≤ K1 * (n + pot π c.J c.j c.st) := by
  unfold Round.learnerRound
  rw [Alg.cost_bind]
  have h1 := hfit.cost c.st.live (fun e => c.aN (c.cls e)) π
  have h2 : (fit c.st.live (fun e => c.aN (c.cls e))).E (ord π)
        (fun P => (c.afterFit tab train validate P).cost (ord π))
      ≤ pot π c.J c.j c.st + (9 * (9 + 2 * h0 + 2 * tauInv) + 2 * hPeers : ℝ) * n :=
    Alg.E_le_of_forall_le _ _ fun P _ => cost_afterFit_le hval htrain htab hInv hj π P
  have hp := pot_nonneg hInv π
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK : (1 : ℝ) ≤ K1 := by
    unfold K1
    have : (0 : ℝ) ≤ (Cfit : ℝ) + 9 * (9 + 2 * h0 + 2 * tauInv) + 2 * hPeers := by positivity
    linarith
  have h3 : pot π c.J c.j c.st ≤ K1 * pot π c.J c.j c.st := le_mul_of_one_le_left hp hK
  have h4 : K1 * (n + pot π c.J c.j c.st)
      = ((Cfit : ℝ) + 9 * (9 + 2 * h0 + 2 * tauInv) + 2 * hPeers) * n + n
        + K1 * pot π c.J c.j c.st := by
    unfold K1
    ring
  rw [h4]
  linarith

end L32

end GenSort
