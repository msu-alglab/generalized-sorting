import GenSort.Learner.Lemma32Val

/-!
# Lemma 3.2, parts 5 and 6: the expectation over the trainings and over the fit (Section 7.2)

* `L32.E_class_le`: per class, the expected heavy and light cost that the training determines
  (Lemmas 5.2 and 5.3, the flag bounds of Section 7.1, and the incomplete classes).
* `L32.E_afterFit_le`: for every fitted order `P`, the expected wrong weight is at most
  `(1 + h₀) D_P + W_j / 9 + A / 12 + K₂ n`.
* `L32.E_learnerRound_le`: averaging over the fit (Lemma 4.1), the expected wrong weight is at
  most `W_j / 3 + K₂ n`.
-/

namespace GenSort

namespace L32

variable {n : ℕ} {c : Round n} {G : SimpleGraph (Fin n)} {tab : Finset (Cell n) → Table n}
  {fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n))}
  {train : Table n → ℕ → Alg (Fin n) (TrainOut n)}
  {validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
    VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)}

/-- Linearity of the expectation for six terms. -/
theorem E_lin6 {V α : Type} (o : V → V → Bool) (t : Alg V α) (c1 c2 c3 c4 c5 c6 : ℝ)
    (g1 g2 g3 g4 g5 g6 : α → ℝ) :
    t.E o (fun a => c1 * g1 a + c2 * g2 a + c3 * g3 a + c4 * g4 a + c5 * g5 a + c6 * g6 a) =
      c1 * t.E o g1 + c2 * t.E o g2 + c3 * t.E o g3 + c4 * t.E o g4 + c5 * t.E o g5
        + c6 * t.E o g6 := by
  simp only [Alg.E_add, Alg.E_const_mul]

/-- The cost of class `i` that depends only on its training. -/
noncomputable def Xc (c : Round n) (tab : Finset (Cell n) → Table n) (π P : Equiv.Perm (Fin n))
    (i : ℕ) (out : TrainOut n) : ℝ :=
  c.tR i * hv0 c tab π P i out + c.aR i * lt0 c tab π P i out + pil c tab P i out

/-! ### A treated class -/

/-- The cost of a treated class is at most a linear combination of the six quantities that
`TrainSpec` controls. -/
theorem Xc_le_of_treated (π P : Equiv.Perm (Fin n)) {i : ℕ} (ht : c.treated tab P i)
    (hT : TreatedFacts c tab P i) (out : TrainOut n) :
    Xc c tab π P i out ≤
      c.tR i * (if out.complete then
          (((c.Bc π P i \ (c.T tab P i).cstar (ord π) out).card : ℝ)) else 0)
        + (c.tR i * (c.Bc π P i).card) * (if out.complete then 0 else 1)
        + c.aR i * (out.rankFlip.card : ℝ)
        + c.aR i * ((mkCells c tab π P i out).card : ℝ)
        + c.aR i * ((flCells c tab π P i out).card : ℝ)
        + ((hPeers + 1 : ℝ) * (c.T tab P i).D * Real.sqrt (c.tR i)) * npil c tab P i out := by
  have hp : pil c tab P i out = (hPeers + 1 : ℝ) * (c.T tab P i).D * Real.sqrt (c.tR i)
      * npil c tab P i out := by
    unfold pil
    exact ite_eq_left ht
  have ha := (c.aR_pos i).le
  have h1 : (0 : ℝ) ≤ (out.rankFlip.card : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((mkCells c tab π P i out).card : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((flCells c tab π P i out).card : ℝ) := Nat.cast_nonneg _
  unfold Xc
  rw [hp]
  by_cases hc : out.complete = true
  · have e1 : hv0 c tab π P i out =
        (((c.Bc π P i \ (c.T tab P i).cstar (ord π) out).card : ℝ)) := by
      unfold hv0
      rw [ite_eq_left (⟨ht, hc⟩ : c.treated tab P i ∧ out.complete = true), hT.B_eq]
    have e2 : lt0 c tab π P i out = (out.rankFlip.card : ℝ) + (mkCells c tab π P i out).card
        + (flCells c tab π P i out).card := by
      unfold lt0
      exact ite_eq_left (⟨ht, hc⟩ : c.treated tab P i ∧ out.complete = true)
    rw [e1, e2, ite_eq_left hc, ite_eq_left hc]
    apply le_of_eq
    ring
  · have e1 : hv0 c tab π P i out = ((c.Bc π P i).card : ℝ) := by
      unfold hv0
      exact ite_eq_right fun h => hc h.2
    have e2 : lt0 c tab π P i out = 0 := by
      unfold lt0
      exact ite_eq_right fun h => hc h.2
    rw [e1, e2, ite_eq_right hc, ite_eq_right hc]
    have := mul_nonneg ha h1
    have := mul_nonneg ha h2
    have := mul_nonneg ha h3
    linarith

/-- Section 7.2, incomplete classes: a class with `Z_i ≥ C₁ n √t_i` is incomplete with
probability at most `1/36`; the others cost at most `C₁ n √t_i`. -/
theorem incomplete_term (htrain : TrainSpec train) (π P : Equiv.Perm (Fin n)) {i : ℕ}
    (hT : TreatedFacts c tab P i) :
    (c.tR i * (c.Bc π P i).card) *
        (train (c.T tab P i) (c.mB tab P i)).E (ord π) (fun out => if out.complete then 0 else 1)
      ≤ c.tR i * (c.Bc π P i).card / 36 + C1 * n * Real.sqrt (c.tR i) := by
  have hs0 : 0 ≤ Real.sqrt (c.tR i) := Real.sqrt_nonneg _
  have hts : Real.sqrt (c.tR i) * Real.sqrt (c.tR i) = c.tR i :=
    Real.mul_self_sqrt (c.tR_pos i).le
  have hB0 : (0 : ℝ) ≤ ((c.Bc π P i).card : ℝ) := Nat.cast_nonneg _
  have htB : 0 ≤ c.tR i * (c.Bc π P i).card := mul_nonneg (c.tR_pos i).le hB0
  have hE1 : (train (c.T tab P i) (c.mB tab P i)).E (ord π)
      (fun out => if out.complete then (0 : ℝ) else 1) ≤ 1 :=
    Alg.E_le_of_forall_le _ _ fun out _ => by split_ifs <;> norm_num
  by_cases hbig : (C1 : ℝ) * n ≤ Real.sqrt (c.tR i) * (c.Bc π P i).card
  · have hmean := mean_records hT.D_pos hT.D_le hT.f_pos (card_Bc_le c π P i)
      (lt_mB_add_one c tab P i) (mul_NOf_le hT.D_le) hbig
    have hne : (c.T tab P i).F.Nonempty := by rw [hT.F_eq]; exact hT.ne
    have hinc := htrain.incomplete (c.T tab P i) (c.mB tab P i) π hne
      (by rw [hT.B_eq, hT.F_eq]; exact hmean)
    have h1 := mul_le_mul_of_nonneg_left hinc htB
    have h2 : (0 : ℝ) ≤ C1 * n * Real.sqrt (c.tR i) := by positivity
    linarith
  · rw [not_le] at hbig
    have h1 := mul_le_mul_of_nonneg_left hE1 htB
    have h2 : c.tR i * (c.Bc π P i).card
        = Real.sqrt (c.tR i) * (Real.sqrt (c.tR i) * (c.Bc π P i).card) := by
      rw [← mul_assoc, hts]
    have h3 := mul_le_mul_of_nonneg_left hbig.le hs0
    have h4 : 0 ≤ c.tR i * (c.Bc π P i).card / 36 := by positivity
    linarith

/-- **A treated class**: Lemma 5.2, Lemma 5.3, the flags and the pilots. -/
theorem E_class_treated (htrain : TrainSpec train) (π P : Equiv.Perm (Fin n)) {i : ℕ}
    (ht : c.treated tab P i) (hT : TreatedFacts c tab P i) :
    (train (c.T tab P i) (c.mB tab P i)).E (ord π) (Xc c tab π P i) ≤
      c.tR i * (c.Bc π P i).card / 9
        + (C1 + 2 * (hPeers + 1) * h0 : ℝ) * n * Real.sqrt (c.tR i)
        + c.aR i * (c.Fc P i).card / 18 + h0 * (c.aR i * (c.Bc π P i).card) := by
  have hmono := Alg.E_mono (ord π) (train (c.T tab P i) (c.mB tab P i))
    (fun out _ => Xc_le_of_treated (c := c) (tab := tab) π P ht hT out)
  rw [E_lin6] at hmono
  have hF2 : n * (c.T tab P i).D ≤ 2 * (c.T tab P i).F.card := by rw [hT.F_eq]; exact hT.nD_le
  have e1 := htrain.miss (c.T tab P i) (c.mB tab P i) π hT.Dstar_le hT.D_le hF2
  rw [hT.B_eq] at e1
  have e2 := incomplete_term (c := c) (tab := tab) htrain π P hT
  have e3 := htrain.rankFlip_card (c.T tab P i) (c.mB tab P i) π hT.Dstar_le hT.D_le hF2
  rw [hT.F_eq] at e3
  have e4 : (train (c.T tab P i) (c.mB tab P i)).E (ord π)
      (fun out => ((mkCells c tab π P i out).card : ℝ)) ≤ (c.Fc P i).card / 36 :=
    (htrain.marked_cells (c.T tab P i) (c.mB tab P i) π hT.Dstar_le hT.D_le hF2).trans_eq
      (by rw [hT.F_eq])
  have e5 : (train (c.T tab P i) (c.mB tab P i)).E (ord π)
      (fun out => ((flCells c tab π P i out).card : ℝ)) ≤ h0 * (c.Bc π P i).card :=
    (htrain.flagged_cells (c.T tab P i) (c.mB tab P i) π).trans_eq (by rw [hT.B_eq])
  have e6 : (train (c.T tab P i) (c.mB tab P i)).E (ord π)
      (fun out => npil c tab P i out) ≤ 2 * n * h0 / (c.T tab P i).D :=
    htrain.pilots_card (c.T tab P i) (c.mB tab P i) π
  have ht0 := (c.tR_pos i).le
  have ha0 := (c.aR_pos i).le
  have hs0 : 0 ≤ Real.sqrt (c.tR i) := Real.sqrt_nonneg _
  have hD : (0 : ℝ) < (c.T tab P i).D := by exact_mod_cast hT.D_pos
  have m1 := mul_le_mul_of_nonneg_left e1 ht0
  have m3 := mul_le_mul_of_nonneg_left e3 ha0
  have m4 := mul_le_mul_of_nonneg_left e4 ha0
  have m5 := mul_le_mul_of_nonneg_left e5 ha0
  have m6 := mul_le_mul_of_nonneg_left e6
    (mul_nonneg (mul_nonneg hPeers_nonneg hD.le) hs0)
  have m6' : (hPeers + 1 : ℝ) * (c.T tab P i).D * Real.sqrt (c.tR i)
      * (2 * n * h0 / (c.T tab P i).D) = 2 * (hPeers + 1) * h0 * n * Real.sqrt (c.tR i) := by
    field_simp
  rw [m6'] at m6
  linarith

/-! ### A class that is not treated -/

/-- Small tables (Section 4.2): a class with `D_i < D*` costs at most `D* n √t_i`. -/
theorem Xc_untreated (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π P : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < c.K) (ht : ¬ c.treated tab P i)
    (out : TrainOut n) :
    Xc c tab π P i out ≤ (Dstar : ℝ) * n * Real.sqrt (c.tR i) := by
  have h1 : hv0 c tab π P i out = ((c.Bc π P i).card : ℝ) := by
    unfold hv0
    exact ite_eq_right fun h => ht h.1
  have h2 : lt0 c tab π P i out = 0 := by
    unfold lt0
    exact ite_eq_right fun h => ht h.1
  have h3 : pil c tab P i out = 0 := by
    unfold pil
    exact ite_eq_right ht
  unfold Xc
  rw [h1, h2, h3]
  have hf := card_Fc_le_of_not_treated htab hInv ht
  have hB : ((c.Bc π P i).card : ℝ) ≤ n * Dstar := by
    exact_mod_cast (card_Bc_le c π P i).trans hf
  have ht1 := le_sqrt_of_le_one (c.tR_pos i).le (c.tR_le_one hj hi)
  have hs0 := Real.sqrt_nonneg (c.tR i)
  have h4 := mul_le_mul ht1 hB (Nat.cast_nonneg _) hs0
  linarith

/-- The constant per class and unit of `n √t_i`. -/
noncomputable def Kc : ℝ := C1 + Dstar + 2 * (hPeers + 1) * h0

/-- **Every class**: the expected cost that its training determines. -/
theorem E_class_le (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j)
    (hj : c.j ≤ c.J) (π P : Equiv.Perm (Fin n)) (i : Fin c.K) :
    (trainFam c tab train P i).E (ord π) (Xc c tab π P i) ≤
      c.tR i * (c.Bc π P i).card / 9 + Kc * n * Real.sqrt (c.tR i)
        + c.aR i * (c.Fc P i).card / 18 + h0 * (c.aR i * (c.Bc π P i).card) := by
  have hs0 : 0 ≤ Real.sqrt (c.tR i) := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB0 : (0 : ℝ) ≤ ((c.Bc π P i).card : ℝ) := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ ((c.Fc P i).card : ℝ) := Nat.cast_nonneg _
  have ht0 := (c.tR_pos i).le
  have ha0 := (c.aR_pos i).le
  unfold Kc
  by_cases ht : c.treated tab P i
  · rw [trainFam_pos ht]
    have h := E_class_treated htrain π P ht (treated_facts htab hInv ht)
    have h1 : (0 : ℝ) ≤ (Dstar : ℝ) * n * Real.sqrt (c.tR i) := by positivity
    linarith
  · rw [trainFam_neg ht, Alg.E_pure]
    have h := Xc_untreated htab hInv hj π P i.2 ht dummyOut
    have h1 : (0 : ℝ) ≤ (C1 + 2 * (hPeers + 1) * h0 : ℝ) * n * Real.sqrt (c.tR i) := by positivity
    have h2 : 0 ≤ c.tR i * (c.Bc π P i).card / 9 := by positivity
    have h3 : 0 ≤ c.aR i * (c.Fc P i).card / 18 := by positivity
    have h4 : 0 ≤ (h0 : ℝ) * (c.aR i * (c.Bc π P i).card) := by positivity
    linarith

/-! ### All classes -/

/-- What can be the output of the trainings: in a treated class, at most `q` stars are
retained. -/
theorem poss_of_mem (htrain : TrainSpec train) (π P : Equiv.Perm (Fin n))
    {outs : Fin c.K → TrainOut n}
    (h : outs ∈ (Alg.piFin c.K (trainFam c tab train P)).outs (ord π)) (i : Fin c.K)
    (ht : c.treated tab P i) : (outs i).ret.length ≤ qOf n (c.T tab P i).D := by
  have h1 := Alg.outs_piFin (ord π) c.K _ outs h i
  rw [trainFam_pos ht] at h1
  exact (htrain.outs _ _ π _ h1).1

theorem hPeers_cast : (hPeers : ℝ) + 1 = 72 := by
  norm_num [hPeers]

/-- The constant `K₂` of Lemma 3.2. -/
noncomputable def K2 : ℝ := 9 * (Kc + 72 * (2 * tauInv))

theorem Kc_nonneg : 0 ≤ Kc := by
  unfold Kc
  positivity

theorem K2_nonneg : 0 ≤ K2 := by
  unfold K2
  have := Kc_nonneg
  positivity

/-- **The expected wrong weight for a fixed fitted order `P`.** -/
theorem E_afterFit_le
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π P : Equiv.Perm (Fin n)) :
    (c.afterFit tab train validate P).E (ord π) (wrongWt π c.J c.j c.st) ≤
      (1 + h0) * c.DP π P + pot π c.J c.j c.st / 9 + c.Atot / 12 + K2 * n := by
  rw [afterFit_E]
  set S : ℝ := ∑ i : Fin c.K, c.aR i * (c.Bc π P i).card with hS
  set R : ℝ := ∑ i : Fin c.K, Real.sqrt (c.tR i) with hR
  set base : ℝ := c.DP π P - S + 72 * (2 * n * tauInv) * R + 2 * (c.Atot / 72) with hbase
  have step1 : (Alg.piFin c.K (trainFam c tab train P)).E (ord π) (fun outs =>
        (validate c.GN c.GN (c.sysM tab P outs) hPeers).E (ord π) fun mM =>
          (validate c.GN c.GN (c.sysF tab P outs) hPeers).E (ord π) fun mF =>
            wrongWt π c.J c.j c.st (c.votes P (c.flip tab P outs mM mF)))
      ≤ (Alg.piFin c.K (trainFam c tab train P)).E (ord π)
          (fun outs => base + ∑ i : Fin c.K, Xc c tab π P i (outs i)) := by
    refine Alg.E_mono _ _ fun outs houts => ?_
    have h1 := E_val_le hval htab hInv hj π P outs
    have h2 := VM_le htab hInv hj P outs (poss_of_mem htrain π P houts)
    have h3 := VF_le htab hInv hj P outs
    rw [hPeers_cast] at h2 h3
    have h4 : ∑ i : Fin c.K, Xc c tab π P i (outs i)
        = ∑ i : Fin c.K, (c.tR i * hv0 c tab π P i (outs i) + c.aR i * lt0 c tab π P i (outs i))
          + ∑ i : Fin c.K, pil c tab P i (outs i) := by
      unfold Xc
      rw [Finset.sum_add_distrib]
    have h5 : ∑ i : Fin c.K, (72 : ℝ) * (2 * n * tauInv) * Real.sqrt (c.tR i)
        = 72 * (2 * n * tauInv) * R := by
      rw [hR, Finset.mul_sum]
    rw [h5] at h2
    linarith
  have step2 : (Alg.piFin c.K (trainFam c tab train P)).E (ord π)
        (fun outs => base + ∑ i : Fin c.K, Xc c tab π P i (outs i))
      = base + ∑ i : Fin c.K, (trainFam c tab train P i).E (ord π) (Xc c tab π P i) := by
    rw [Alg.E_add (ord π) _ (fun _ => base)
      (fun outs : Fin c.K → TrainOut n => ∑ i : Fin c.K, Xc c tab π P i (outs i)), Alg.E_const,
      Alg.E_piFin_sum]
  have step3 : ∑ i : Fin c.K, (trainFam c tab train P i).E (ord π) (Xc c tab π P i)
      ≤ ∑ i : Fin c.K, (c.tR i * (c.Bc π P i).card / 9 + Kc * n * Real.sqrt (c.tR i)
          + c.aR i * (c.Fc P i).card / 18 + h0 * (c.aR i * (c.Bc π P i).card)) :=
    Finset.sum_le_sum fun i _ => E_class_le htrain htab hInv hj π P i
  have step4 : ∑ i : Fin c.K, (c.tR i * (c.Bc π P i).card / 9 + Kc * n * Real.sqrt (c.tR i)
          + c.aR i * (c.Fc P i).card / 18 + h0 * (c.aR i * (c.Bc π P i).card))
      = (∑ i : Fin c.K, c.tR i * (c.Bc π P i).card) / 9 + Kc * n * R
          + (∑ i : Fin c.K, c.aR i * (c.Fc P i).card) / 18 + h0 * S := by
    rw [hS, hR]
    simp only [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have hZ := Round.sum_tR_Bc_le hInv π P
  have hAf := Round.sum_aR_Fc_le hInv P
  have hSD : S ≤ c.DP π P := Round.sum_aR_Bc_le_DP hInv π P
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (c.aR_pos i).le (Nat.cast_nonneg _)
  have hR9 : R ≤ 9 := (c.sum_sqrt_tR_le hj).trans Round.Gam_le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hh0 : (0 : ℝ) ≤ (h0 : ℝ) := Nat.cast_nonneg _
  have hKc := Kc_nonneg
  have p1 : Kc * n * R ≤ Kc * n * 9 := mul_le_mul_of_nonneg_left hR9 (mul_nonneg hKc hn0)
  have p2 : 72 * (2 * n * tauInv) * R ≤ 72 * (2 * n * tauInv) * 9 :=
    mul_le_mul_of_nonneg_left hR9 (by positivity)
  have p3 : (h0 : ℝ) * S ≤ h0 * c.DP π P := mul_le_mul_of_nonneg_left hSD hh0
  have hK2 : K2 * n = Kc * n * 9 + 72 * (2 * n * tauInv) * 9 := by
    unfold K2
    ring
  rw [hK2]
  linarith

/-! ### The fit -/

theorem epsFit_le : (1 + (h0 : ℝ)) * (2 / epsFitInv) ≤ 1 / 40 := by
  have h : (epsFitInv : ℝ) = 80 * (2 + h0) := by
    unfold epsFitInv
    push_cast
    ring
  have hh0 : (0 : ℝ) ≤ (h0 : ℝ) := Nat.cast_nonneg _
  rw [h, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem pot_nonneg (hInv : c.st.Inv G c.J c.j) (π : Equiv.Perm (Fin n)) :
    0 ≤ pot π c.J c.j c.st :=
  (Atot_nonneg c).trans (Round.Atot_le_pot hInv π)

/-- Lemma 4.1 in terms of `D_P` and `A`. -/
theorem E_fit_DP_le (hfit : FitSpec fit) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π : Equiv.Perm (Fin n)) :
    (fit c.st.live (fun e => c.aN (c.cls e))).E (ord π) (fun P => c.DP π P)
      ≤ 2 / epsFitInv * c.Atot := by
  have e := hfit.err c.st.live (fun e => c.aN (c.cls e)) π
    (fun e he => Round.lt_of_mem_live hInv he) (fun e _ => aN_pos c _)
  have h1 : (fun P => c.DP π P) = fun P => c.kap *
      ∑ e ∈ c.st.live.filter (fun e => ord P e.1 e.2 ≠ ord π e.1 e.2), (c.aN (c.cls e) : ℝ) :=
    funext fun P => Round.DP_eq hInv hj π P
  rw [h1, Alg.E_const_mul, Round.Atot_eq hInv hj]
  calc c.kap * _ ≤ c.kap * (2 / epsFitInv * ∑ e ∈ c.st.live, (c.aN (c.cls e) : ℝ)) :=
        mul_le_mul_of_nonneg_left e c.kap_pos.le
    _ = 2 / epsFitInv * (c.kap * ∑ e ∈ c.st.live, (c.aN (c.cls e) : ℝ)) := by ring

/-- **Lemma 3.2, the wrong votes**: the expected wrong weight of a round of the learner is at
most `W_j / 3 + K₂ n`. -/
theorem E_learnerRound_le (hfit : FitSpec fit)
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J)
    (π : Equiv.Perm (Fin n)) :
    (c.learnerRound tab fit train validate).E (ord π) (wrongWt π c.J c.j c.st)
      ≤ pot π c.J c.j c.st / 3 + K2 * n := by
  unfold Round.learnerRound
  rw [Alg.E_bind]
  have h1 : (fit c.st.live (fun e => c.aN (c.cls e))).E (ord π)
        (fun P => (c.afterFit tab train validate P).E (ord π) (wrongWt π c.J c.j c.st))
      ≤ (fit c.st.live (fun e => c.aN (c.cls e))).E (ord π)
        (fun P => (1 + h0) * c.DP π P
          + (pot π c.J c.j c.st / 9 + c.Atot / 12 + K2 * n)) :=
    Alg.E_mono _ _ fun P _ => by
      have := E_afterFit_le hval htrain htab hInv hj π P
      linarith
  rw [Alg.E_add (ord π) _ (fun P => (1 + h0) * c.DP π P)
    (fun _ => pot π c.J c.j c.st / 9 + c.Atot / 12 + K2 * n), Alg.E_const,
    Alg.E_const_mul] at h1
  have h2 := E_fit_DP_le hfit hInv hj π
  have hA0 := Atot_nonneg c
  have hA := Round.Atot_le_pot hInv π
  have hh0 : (0 : ℝ) ≤ 1 + (h0 : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hh0
  have h4 : (1 + (h0 : ℝ)) * (2 / epsFitInv * c.Atot) ≤ 1 / 40 * c.Atot := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right epsFit_le hA0
  linarith

end L32

end GenSort
