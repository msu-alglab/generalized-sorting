import GenSort.Learner.Lemma32Point

/-!
# Lemma 3.2, part 4: the expectation over the two validations (Section 7.1)

For fixed outputs `outs` of the trainings, `L32.E_val_le` averages the pointwise bound
`L32.wrongWt_point` over the marks of the two systems, with Lemma 6.1 (`ValidateSpec.heavy` and
`ValidateSpec.light`).  The resulting terms `VM`, `VF` are then bounded deterministically:
`L32.VM_le` (marked left copies left unmarked cost `2(h+1)Γn/τ`) and `L32.VF_le` (flagged stars
left unmarked cost `(h+1) D_i √t_i` per pilot).
-/

namespace GenSort

namespace L32

variable {n : ℕ} {c : Round n} {G : SimpleGraph (Fin n)} {tab : Finset (Cell n) → Table n}
  {train : Table n → ℕ → Alg (Fin n) (TrainOut n)}
  {validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
    VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)}

/-! ### Unfolding the part of a round after the fit -/

open Classical in
/-- The trainings of a round: a treated class is trained, the others return `dummyOut`. -/
noncomputable def trainFam (c : Round n) (tab : Finset (Cell n) → Table n)
    (train : Table n → ℕ → Alg (Fin n) (TrainOut n)) (P : Equiv.Perm (Fin n)) :
    Fin c.K → Alg (Fin n) (TrainOut n) :=
  fun i => if c.treated tab P i then train (c.T tab P i) (c.mB tab P i) else pure dummyOut

theorem trainFam_pos {P : Equiv.Perm (Fin n)} {i : Fin c.K} (h : c.treated tab P i) :
    trainFam c tab train P i = train (c.T tab P i) (c.mB tab P i) := by
  unfold trainFam
  exact ite_eq_left h

theorem trainFam_neg {P : Equiv.Perm (Fin n)} {i : Fin c.K} (h : ¬ c.treated tab P i) :
    trainFam c tab train P i = pure dummyOut := by
  unfold trainFam
  exact ite_eq_right h

theorem afterFit_eq (c : Round n) (tab : Finset (Cell n) → Table n)
    (train : Table n → ℕ → Alg (Fin n) (TrainOut n))
    (validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)) (P : Equiv.Perm (Fin n)) :
    c.afterFit tab train validate P =
      Alg.piFin c.K (trainFam c tab train P) >>= fun outs =>
      validate c.GN c.GN (c.sysM tab P outs) hPeers >>= fun mM =>
      validate c.GN c.GN (c.sysF tab P outs) hPeers >>= fun mF =>
      pure (c.votes P (c.flip tab P outs mM mF)) := rfl

theorem afterFit_E (c : Round n) (tab : Finset (Cell n) → Table n)
    (train : Table n → ℕ → Alg (Fin n) (TrainOut n))
    (validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)) (P : Equiv.Perm (Fin n))
    (o : Fin n → Fin n → Bool) (g : (Edge n → Bool) → ℝ) :
    (c.afterFit tab train validate P).E o g =
      (Alg.piFin c.K (trainFam c tab train P)).E o fun outs =>
        (validate c.GN c.GN (c.sysM tab P outs) hPeers).E o fun mM =>
          (validate c.GN c.GN (c.sysF tab P outs) hPeers).E o fun mF =>
            g (c.votes P (c.flip tab P outs mM mF)) := by
  rw [afterFit_eq]
  simp only [Alg.E_bind, Alg.E_pure]

/-! ### The expectation over the marks -/

/-- What Lemma 6.1 gives for the mark system: the marked left copies left unmarked, and the
groups marked without being ideally marked. -/
noncomputable def VM (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) : ℝ :=
  ∑ i : Fin c.K, c.tR i * ((hPeers + 1 : ℝ) * (c.Fc P i).card * ((c.sysM tab P outs).U i).card
      / (((c.sysM tab P outs).m i : ℝ) + 1))
    + c.kap * (listWt (c.sysM tab P outs) / (hPeers + 1))

/-- What Lemma 6.1 gives for the flag system. -/
noncomputable def VF (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) : ℝ :=
  ∑ i : Fin c.K, c.tR i * ((hPeers + 1 : ℝ) * (c.Fc P i).card * ((c.sysF tab P outs).U i).card
      / (((c.sysF tab P outs).m i : ℝ) + 1))
    + c.kap * (listWt (c.sysF tab P outs) / (hPeers + 1))

theorem E_valM_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) :
    (validate c.GN c.GN (c.sysM tab P outs) hPeers).E (ord π) (fun mM =>
        ∑ i : Fin c.K, c.tR i * ((missed (c.sysM tab P outs) (ord π) mM i).card : ℝ)
          + c.kap * lightWrong (c.sysM tab P outs) (ord π) mM)
      ≤ VM c tab P outs :=
  validate_E_le (hval c.GN c.GN) (c.sysM tab P outs) hPeers (sysM_WF htab hInv P outs) π
    (fun i => c.tR i) (fun i => (c.tR_pos i).le) c.kap c.kap_pos.le

theorem E_valF_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n))
    (outs : Fin c.K → TrainOut n) :
    (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) (fun mF =>
        ∑ i : Fin c.K, c.tR i * ((missed (c.sysF tab P outs) (ord π) mF i).card : ℝ)
          + c.kap * lightWrong (c.sysF tab P outs) (ord π) mF)
      ≤ VF c tab P outs :=
  validate_E_le (hval c.GN c.GN) (c.sysF tab P outs) hPeers (sysF_WF htab hInv P outs) π
    (fun i => c.tR i) (fun i => (c.tR_pos i).le) c.kap c.kap_pos.le

/-- **The expected wrong weight over the two validations**, for fixed outputs of the trainings. -/
theorem E_val_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) :
    (validate c.GN c.GN (c.sysM tab P outs) hPeers).E (ord π) (fun mM =>
        (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) (fun mF =>
          wrongWt π c.J c.j c.st (c.votes P (c.flip tab P outs mM mF))))
      ≤ c.DP π P - ∑ i : Fin c.K, c.aR i * (c.Bc π P i).card
        + ∑ i : Fin c.K, (c.tR i * hv0 c tab π P i (outs i) + c.aR i * lt0 c tab π P i (outs i))
        + VM c tab P outs + VF c tab P outs := by
  set base : ℝ := c.DP π P - ∑ i : Fin c.K, c.aR i * (c.Bc π P i).card
    + ∑ i : Fin c.K, (c.tR i * hv0 c tab π P i (outs i) + c.aR i * lt0 c tab π P i (outs i))
    with hbase
  set hM : (c.GN → Bool) → ℝ := fun mM =>
    ∑ i : Fin c.K, c.tR i * ((missed (c.sysM tab P outs) (ord π) mM i).card : ℝ)
      + c.kap * lightWrong (c.sysM tab P outs) (ord π) mM with hhM
  set hF : (c.GN → Bool) → ℝ := fun mF =>
    ∑ i : Fin c.K, c.tR i * ((missed (c.sysF tab P outs) (ord π) mF i).card : ℝ)
      + c.kap * lightWrong (c.sysF tab P outs) (ord π) mF with hhF
  have h1 : ∀ mM : c.GN → Bool,
      (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) (fun mF =>
          wrongWt π c.J c.j c.st (c.votes P (c.flip tab P outs mM mF)))
        ≤ (base + hM mM) + VF c tab P outs := by
    intro mM
    calc (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) (fun mF =>
          wrongWt π c.J c.j c.st (c.votes P (c.flip tab P outs mM mF)))
        ≤ (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π)
            (fun mF => (base + hM mM) + hF mF) :=
          Alg.E_mono _ _ fun mF _ => wrongWt_point htab hInv hj π P outs mM mF
      _ = (base + hM mM) + (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) hF := by
          rw [Alg.E_add (ord π) _ (fun _ => base + hM mM) hF, Alg.E_const]
      _ ≤ (base + hM mM) + VF c tab P outs :=
          add_le_add_right (E_valF_le hval htab hInv π P outs) _
  calc (validate c.GN c.GN (c.sysM tab P outs) hPeers).E (ord π) (fun mM =>
        (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) (fun mF =>
          wrongWt π c.J c.j c.st (c.votes P (c.flip tab P outs mM mF))))
      ≤ (validate c.GN c.GN (c.sysM tab P outs) hPeers).E (ord π)
          (fun mM => hM mM + (base + VF c tab P outs)) :=
        Alg.E_mono _ _ fun mM _ => by have := h1 mM; linarith
    _ = (validate c.GN c.GN (c.sysM tab P outs) hPeers).E (ord π) hM
          + (base + VF c tab P outs) := by
        rw [Alg.E_add (ord π) _ hM (fun _ => base + VF c tab P outs), Alg.E_const]
    _ ≤ VM c tab P outs + (base + VF c tab P outs) :=
        add_le_add_left (E_valM_le hval htab hInv π P outs) _
    _ = base + VM c tab P outs + VF c tab P outs := by ring

/-! ### The weight of the groups with nonempty lists -/

theorem kap_listWt_M_le (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) :
    c.kap * listWt (c.sysM tab P outs) ≤ ∑ i : Fin c.K, c.aR i * (c.Fc P i).card := by
  classical
  unfold listWt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hk := c.kap_pos
  by_cases hact : c.active tab P outs i
  · have hT := treated_facts htab hInv hact.1
    have ha : c.aR i = c.aN i * c.kap := c.aR_eq_aN_mul_kap hj i.2
    have h1 : (∑ x : Copy n, if ((c.sysM tab P outs).S (i, x)).Nonempty then
        ((c.sysM tab P outs).lw (i, x) : ℝ) else 0)
        ≤ ∑ x : Copy n, ((c.sysM tab P outs).lw (i, x) : ℝ) :=
      Finset.sum_le_sum fun x _ => by split_ifs <;> simp
    have h2 : (∑ x : Copy n, ((c.sysM tab P outs).lw (i, x) : ℝ)) = c.aN i * (c.Fc P i).card := by
      have h3 := sum_fiber (c.T tab P i).F (c.T tab P i).head
      rw [hT.F_eq] at h3
      rw [← h3]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sysM_lw, hT.F_eq]
      push_cast
      rfl
    calc c.kap * _ ≤ c.kap * (c.aN i * (c.Fc P i).card) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hk.le
      _ = c.aR i * (c.Fc P i).card := by rw [ha]; ring
  · have h1 : (∑ x : Copy n, if ((c.sysM tab P outs).S (i, x)).Nonempty then
        ((c.sysM tab P outs).lw (i, x) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [sysM_S_eq_empty (g := (i, x)) hact]
      simp
    rw [h1, mul_zero]
    exact mul_nonneg (c.aR_pos i).le (Nat.cast_nonneg _)

theorem kap_listWt_F_le (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) :
    c.kap * listWt (c.sysF tab P outs) ≤ ∑ i : Fin c.K, c.aR i * (c.Fc P i).card := by
  classical
  unfold listWt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hk := c.kap_pos
  by_cases hact : c.active tab P outs i
  · have hT := treated_facts htab hInv hact.1
    have ha : c.aR i = c.aN i * c.kap := c.aR_eq_aN_mul_kap hj i.2
    have h1 : (∑ v : Copy n, if ((c.sysF tab P outs).S (i, v)).Nonempty then
        ((c.sysF tab P outs).lw (i, v) : ℝ) else 0)
        ≤ ∑ v : Copy n, ((c.sysF tab P outs).lw (i, v) : ℝ) :=
      Finset.sum_le_sum fun v _ => by split_ifs <;> simp
    have h2 : (∑ v : Copy n, ((c.sysF tab P outs).lw (i, v) : ℝ)) = c.aN i * (c.Fc P i).card := by
      have h3 := sum_fiber (c.T tab P i).F (c.T tab P i).star
      rw [hT.F_eq] at h3
      rw [← h3]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sysF_lw, hT.F_eq]
      push_cast
      rfl
    calc c.kap * _ ≤ c.kap * (c.aN i * (c.Fc P i).card) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hk.le
      _ = c.aR i * (c.Fc P i).card := by rw [ha]; ring
  · have h1 : (∑ v : Copy n, if ((c.sysF tab P outs).S (i, v)).Nonempty then
        ((c.sysF tab P outs).lw (i, v) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [sysF_S_eq_empty (g := (i, v)) hact]
      simp
    rw [h1, mul_zero]
    exact mul_nonneg (c.aR_pos i).le (Nat.cast_nonneg _)

theorem Atot_nonneg (c : Round n) : 0 ≤ c.Atot :=
  Finset.sum_nonneg fun _ _ => (c.aR_pos _).le

theorem DP_nonneg (c : Round n) (π P : Equiv.Perm (Fin n)) : 0 ≤ c.DP π P :=
  Finset.sum_nonneg fun _ _ => (c.aR_pos _).le

/-! ### Marked left copies and flagged stars left unmarked -/

/-- Section 7.1 for `M`: with equation (4) and `D q ≤ 2n/τ`. -/
theorem valM_term {f D m U n : ℕ} {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hD : 0 < D)
    (hm : (f : ℝ) * s / D < m + 1) (hU : U * D ≤ 2 * n * tauInv) :
    s * s * (h * f * U / ((m : ℝ) + 1)) ≤ h * (2 * n * tauInv) * s := by
  have h4 := eq4' hs hD hm
  have hU' : (U : ℝ) * D ≤ 2 * n * tauInv := by exact_mod_cast hU
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  calc s * s * (h * f * U / ((m : ℝ) + 1)) = h * U * (s * s * f / (m + 1)) := by ring
    _ ≤ h * U * (D * s) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hh hU0)
    _ = h * (U * D) * s := by ring
    _ ≤ h * (2 * n * tauInv) * s := by gcongr

/-- Section 7.1 for `F`: with equation (4). -/
theorem valF_term {f D m U p : ℕ} {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hD : 0 < D)
    (hm : (f : ℝ) * s / D < m + 1) (hU : U ≤ p) :
    s * s * (h * f * U / ((m : ℝ) + 1)) ≤ h * D * s * p := by
  have h4 := eq4' hs hD hm
  have hU' : (U : ℝ) ≤ p := by exact_mod_cast hU
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  calc s * s * (h * f * U / ((m : ℝ) + 1)) = h * U * (s * s * f / (m + 1)) := by ring
    _ ≤ h * U * (D * s) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hh hU0)
    _ = h * D * s * U := by ring
    _ ≤ h * D * s * p := by gcongr

theorem hPeers_nonneg : (0 : ℝ) ≤ (hPeers : ℝ) + 1 := by positivity

/-- **The marks left unmarked and the wrong marks of `M`.** -/
theorem VM_le (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n)
    (hposs : ∀ i : Fin c.K, c.treated tab P i → (outs i).ret.length ≤ qOf n (c.T tab P i).D) :
    VM c tab P outs ≤
      ∑ i : Fin c.K, (hPeers + 1 : ℝ) * (2 * n * tauInv) * Real.sqrt (c.tR i)
        + c.Atot / (hPeers + 1) := by
  unfold VM
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · have hs := Real.sqrt_nonneg (c.tR i)
    by_cases hact : c.active tab P outs i
    · have hT := treated_facts htab hInv hact.1
      rw [sysM_m_pos hact]
      have hU : ((c.sysM tab P outs).U i).card * (c.T tab P i).D ≤ 2 * n * tauInv :=
        calc ((c.sysM tab P outs).U i).card * (c.T tab P i).D
            ≤ qOf n (c.T tab P i).D * (c.T tab P i).D :=
              Nat.mul_le_mul_right _ ((card_sysM_U_le i).trans (hposs i hact.1))
          _ = (c.T tab P i).D * qOf n (c.T tab P i).D := Nat.mul_comm _ _
          _ ≤ 2 * n * tauInv := mul_qOf_le n _
      have h := valM_term hs hPeers_nonneg hT.D_pos (lt_mB_add_one c tab P i) hU
      rw [Real.mul_self_sqrt (c.tR_pos i).le] at h
      exact h
    · rw [sysM_U_eq_empty hact]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
      positivity
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((kap_listWt_M_le htab hInv hj P outs).trans (Round.sum_aR_Fc_le hInv P)) hPeers_nonneg

section Pilots

variable (c : Round n) (tab : Finset (Cell n) → Table n) (P : Equiv.Perm (Fin n))

/-- The number of pilots among the left copies of class `i`. -/
noncomputable def npil (i : ℕ) (out : TrainOut n) : ℝ :=
  ((((c.T tab P i).F.image (c.T tab P i).head).filter fun x => out.pilots x = true).card : ℝ)

open Classical in
/-- The bound of Lemma 6.1 (c) for the flag system in class `i`: `(h + 1) D_i √t_i` per pilot. -/
noncomputable def pil (i : ℕ) (out : TrainOut n) : ℝ :=
  if c.treated tab P i then
    (hPeers + 1 : ℝ) * (c.T tab P i).D * Real.sqrt (c.tR i) * npil c tab P i out
  else 0

theorem npil_nonneg (i : ℕ) (out : TrainOut n) : 0 ≤ npil c tab P i out := Nat.cast_nonneg _

theorem pil_nonneg (i : ℕ) (out : TrainOut n) : 0 ≤ pil c tab P i out := by
  unfold pil
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg hPeers_nonneg (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)) (npil_nonneg c tab P i out)
  · exact le_rfl

end Pilots

/-- **The flags left unmarked and the wrong marks of `F`.** -/
theorem VF_le (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) :
    VF c tab P outs ≤ ∑ i : Fin c.K, pil c tab P i (outs i) + c.Atot / (hPeers + 1) := by
  unfold VF
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · have hs := Real.sqrt_nonneg (c.tR i)
    by_cases hact : c.active tab P outs i
    · have hT := treated_facts htab hInv hact.1
      rw [sysF_m_pos hact]
      have h := valF_term hs hPeers_nonneg hT.D_pos (lt_mB_add_one c tab P i)
        (card_sysF_U_le (tab := tab) (P := P) (outs := outs) i)
      rw [Real.mul_self_sqrt (c.tR_pos i).le] at h
      have hp : pil c tab P i (outs i) = (hPeers + 1 : ℝ) * (c.T tab P i).D
          * Real.sqrt (c.tR i) * npil c tab P i (outs i) := by
        unfold pil
        exact ite_eq_left hact.1
      rw [hp]
      exact h
    · rw [sysF_U_eq_empty hact]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
      exact pil_nonneg c tab P i (outs i)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((kap_listWt_F_le htab hInv hj P outs).trans (Round.sum_aR_Fc_le hInv P)) hPeers_nonneg

end L32

end GenSort
