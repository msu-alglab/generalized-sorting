import GenSort.Predict.Defs

/-!
# Proposition 3.1 (the score window)

If in every round the learner makes at most `K₁ (n + W_j)` comparisons in expectation and its
wrong votes have expected weight at most `W_j / 3 + K₂ n`, then the prediction stage makes
`O(n J)` comparisons in expectation and leaves `O(n J)` wrong labels in expectation.
-/

namespace GenSort

variable {n : ℕ}

theorem cc_pos : 0 < cc := by norm_num [cc]
theorem one_lt_cc : 1 < cc := by norm_num [cc]
theorem cc_ne_zero : cc ≠ 0 := cc_pos.ne'

/-- `λ = c^{-7} · 2/3 + c^9 · 1/3 < 0.978`. -/
noncomputable def lam : ℝ := cc ^ (-7 : ℤ) * (2 / 3) + cc ^ (9 : ℤ) / 3

theorem lam_lt : lam < 0.978 := by
  norm_num [lam, cc]

theorem lam_pos : 0 < lam := by
  have h1 : 0 < cc ^ (-7 : ℤ) := zpow_pos cc_pos _
  have h2 : 0 < cc ^ (9 : ℤ) := zpow_pos cc_pos _
  unfold lam; positivity

/-- `α = 1 / (1 - λ)`. -/
noncomputable def alphaC : ℝ := 1 / (1 - lam)

theorem alphaC_ge_one : 1 ≤ alphaC := by
  have h1 := lam_lt
  have h2 := lam_pos
  unfold alphaC
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem alphaC_mul : alphaC * (1 - lam) = 1 := by
  have h1 := lam_lt
  unfold alphaC
  rw [one_div, inv_mul_cancel₀ (by linarith)]

theorem cc9_sub_pos : 0 < cc ^ (9 : ℤ) - cc ^ (-7 : ℤ) := by
  norm_num [cc]

theorem wt_pos (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) (e : Edge n) :
    0 < wt π J j st e := zpow_pos cc_pos _

theorem pot_nonneg (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) : 0 ≤ pot π J j st :=
  Finset.sum_nonneg fun e _ => (wt_pos π J j st e).le

theorem wrongWt_nonneg (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) (h : Edge n → Bool) :
    0 ≤ wrongWt π J j st h :=
  Finset.sum_nonneg fun e _ => (wt_pos π J j st e).le

/-! ### One round -/

theorem signedScore_step (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) (h : Edge n → Bool)
    (e : Edge n) (he : e ∈ st.live) :
    signedScore π (st.step J j h) e
      = signedScore π st e + if h e = truth π e then 1 else -1 := by
  simp only [signedScore, PState.step, he, ite_true, newScore, voteVal]
  cases truth π e <;> cases h e <;> simp <;> ring

/-- The weight of a live edge after a round, with respect to the next window: `c^{-7}` times the
old weight after a right vote and `c^{9}` times after a wrong vote. -/
theorem wt_step (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) (h : Edge n → Bool)
    (e : Edge n) (he : e ∈ st.live) :
    wt π J (j + 1) (st.step J j h) e
      = wt π J j st e * (if h e = truth π e then cc ^ (-7 : ℤ) else cc ^ (9 : ℤ)) := by
  unfold wt
  rw [signedScore_step π J j st h e he]
  by_cases hv : h e = truth π e
  · simp only [hv, ite_true]
    rw [← zpow_add₀ cc_ne_zero]
    congr 1
    push_cast
    ring
  · simp only [hv, ite_false]
    rw [← zpow_add₀ cc_ne_zero]
    congr 1
    push_cast
    ring

/-- An edge committed to a wrong label has weight at least one with respect to the next
window. -/
theorem one_le_wt_of_wrong_commit (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n)
    (h : Edge n → Bool) (e : Edge n) (he : e ∈ st.live) (hns : ¬ staysLive J j st h e)
    (hw : decide (0 < newScore st h e) ≠ truth π e) :
    1 ≤ wt π J (j + 1) (st.step J j h) e := by
  unfold wt
  apply one_le_zpow₀ one_lt_cc.le
  have hs : signedScore π (st.step J j h) e = -|newScore st h e| := by
    simp only [signedScore, PState.step, he, ite_true]
    cases ht : truth π e
    · have : 0 < newScore st h e := by simpa [ht] using hw
      simp [abs_of_pos this]
    · have : ¬ 0 < newScore st h e := by simpa [ht] using hw
      simp [abs_of_nonpos (not_lt.1 this)]
  rw [hs]
  simp only [staysLive, not_le] at hns
  push_cast
  linarith

theorem inv_step {G : SimpleGraph (Fin n)} {J j : ℕ} {st : PState n} (hInv : st.Inv G J j)
    (h : Edge n → Bool) : (st.step J j h).Inv G J (j + 1) := by
  refine ⟨fun e he => hInv.1 (Finset.mem_of_mem_filter e he), fun e he => ?_⟩
  have h1 := Finset.mem_filter.1 he
  simp only [PState.step, h1.1, ite_true]
  have := h1.2
  simp only [staysLive] at this
  push_cast
  linarith

open Classical in
/-- The committed wrong edges after a round: the old ones and the live edges committed to a wrong
label in this round. -/
theorem wrongCommitted_step (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) {J j : ℕ}
    {st : PState n} (hInv : st.Inv G J j) (h : Edge n → Bool) :
    wrongCommitted G π (st.step J j h)
      = wrongCommitted G π st
        + (st.live.filter fun e => ¬ staysLive J j st h e ∧
            decide (0 < newScore st h e) ≠ truth π e).card := by
  unfold wrongCommitted
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    have hlive : (st.step J j h).live = st.live.filter (staysLive J j st h) := rfl
    have hlabel : (st.step J j h).label e = if e ∈ st.live ∧ ¬ staysLive J j st h e
        then decide (0 < newScore st h e) else st.label e := rfl
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, hlive, hlabel]
    by_cases hl : e ∈ st.live
    · have he : e ∈ edgesOf G := hInv.1 hl
      by_cases hs : staysLive J j st h e <;> simp [hl, hs, he]
    · simp [hl]
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_filter, Finset.mem_sdiff] at he he'
    exact he.1.2 he'.1

/-- The heart of Proposition 3.1: `W_{j+1} + R_j ≤ c^{-7} W_j + (c^9 - c^{-7}) ∑_{wrong} w_e`,
where `R_j` is the number of edges committed to a wrong label in round `j`. -/
theorem pot_step_le (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) {J j : ℕ} {st : PState n}
    (hInv : st.Inv G J j) (h : Edge n → Bool) :
    pot π J (j + 1) (st.step J j h)
        + ((wrongCommitted G π (st.step J j h) : ℝ) - wrongCommitted G π st)
      ≤ cc ^ (-7 : ℤ) * pot π J j st + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * wrongWt π J j st h := by
  classical
  rw [wrongCommitted_step G π hInv h]
  push_cast
  rw [add_sub_cancel_left]
  -- the right-hand side is the sum of the new weights of all live edges
  have hR : cc ^ (-7 : ℤ) * pot π J j st + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * wrongWt π J j st h
      = ∑ e ∈ st.live, wt π J (j + 1) (st.step J j h) e := by
    have hsplit := Finset.sum_filter_add_sum_filter_not st.live (fun e => h e ≠ truth π e)
      (fun e => wt π J j st e)
    have h1 : ∑ e ∈ st.live, wt π J (j + 1) (st.step J j h) e
        = ∑ e ∈ st.live, wt π J j st e * (if h e = truth π e then cc ^ (-7 : ℤ) else cc ^ (9 : ℤ)) :=
      Finset.sum_congr rfl fun e he => wt_step π J j st h e he
    rw [h1, ← Finset.sum_filter_add_sum_filter_not st.live (fun e => h e ≠ truth π e)]
    have h2 : ∑ e ∈ st.live.filter (fun e => h e ≠ truth π e),
        wt π J j st e * (if h e = truth π e then cc ^ (-7 : ℤ) else cc ^ (9 : ℤ))
        = cc ^ (9 : ℤ) * wrongWt π J j st h := by
      rw [wrongWt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have := (Finset.mem_filter.1 he).2
      simp only [this, ite_false]; ring
    have h3 : ∑ e ∈ st.live.filter (fun e => ¬ h e ≠ truth π e),
        wt π J j st e * (if h e = truth π e then cc ^ (-7 : ℤ) else cc ^ (9 : ℤ))
        = cc ^ (-7 : ℤ) * ∑ e ∈ st.live.filter (fun e => ¬ h e ≠ truth π e), wt π J j st e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have := (Finset.mem_filter.1 he).2
      simp only [not_not] at this
      simp only [this, ite_true]; ring
    rw [h2, h3]
    have h4 : pot π J j st = wrongWt π J j st h
        + ∑ e ∈ st.live.filter (fun e => ¬ h e ≠ truth π e), wt π J j st e := by
      rw [pot, wrongWt]; exact hsplit.symm
    rw [h4]; ring
  rw [hR]
  -- the left-hand side, edge by edge
  have hL1 : pot π J (j + 1) (st.step J j h)
      = ∑ e ∈ st.live, if staysLive J j st h e then wt π J (j + 1) (st.step J j h) e else 0 := by
    rw [pot]
    simp only [PState.step]
    rw [Finset.sum_filter]
  have hL2 : ((st.live.filter fun e => ¬ staysLive J j st h e ∧
      decide (0 < newScore st h e) ≠ truth π e).card : ℝ)
      = ∑ e ∈ st.live, if (¬ staysLive J j st h e ∧
          decide (0 < newScore st h e) ≠ truth π e) then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hpos := (wt_pos π J (j + 1) (st.step J j h) e).le
  by_cases hs : staysLive J j st h e
  · simp [hs]
  · by_cases hw : decide (0 < newScore st h e) ≠ truth π e
    · have := one_le_wt_of_wrong_commit π J j st h e he hs hw
      split_ifs <;> first | (exfalso; tauto) | linarith
    · split_ifs <;> first | (exfalso; tauto) | linarith

/-! ### All rounds -/

/-- At the end (round index `J`), the wrong labels are the committed wrong edges and at most all
live edges, each of which has weight one. -/
theorem wrongCount_le_final (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) {J : ℕ}
    {st : PState n} (hInv : st.Inv G J J) :
    (wrongCount G π st : ℝ) ≤ wrongCommitted G π st + pot π J J st := by
  classical
  have hpot : pot π J J st = st.live.card := by
    rw [pot, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun e he => ?_
    have h0 : st.score e = 0 := by
      have := hInv.2 e he
      have h2 : |st.score e| ≤ 0 := by linarith
      exact abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
    simp [wt, signedScore, h0]
  rw [hpot]
  have : wrongCount G π st ≤ wrongCommitted G π st + st.live.card := by
    unfold wrongCount wrongCommitted
    calc ((edgesOf G).filter fun e => st.label e ≠ truth π e).card
        ≤ (((edgesOf G \ st.live).filter fun e => st.label e ≠ truth π e) ∪ st.live).card := by
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at he ⊢
          by_cases hl : e ∈ st.live
          · exact Or.inr hl
          · exact Or.inl ⟨⟨he.1, hl⟩, he.2⟩
      _ ≤ _ := Finset.card_union_le _ _
  exact_mod_cast this

/-- **Proposition 3.1**, inductive form: bounds for the last `r` rounds from any state. -/
theorem predictR_bounds (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (L : Learner n)
    (J : ℕ) (K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hL : ∀ j, j < J → ∀ st : PState n, st.Inv G J j →
      (L j st).cost (ord π) ≤ K1 * (n + pot π J j st) ∧
      (L j st).E (ord π) (wrongWt π J j st) ≤ pot π J j st / 3 + K2 * n) :
    ∀ r, r ≤ J → ∀ st : PState n, st.Inv G J (J - r) →
      (predictR L J r st).cost (ord π)
          ≤ K1 * (r * n * (1 + alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2))
            + alphaC * pot π J (J - r) st) ∧
      (predictR L J r st).E (ord π) (fun st' => (wrongCount G π st' : ℝ))
          ≤ wrongCommitted G π st + alphaC * pot π J (J - r) st
            + alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2) * r * n := by
  set κ : ℝ := (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2 with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg cc9_sub_pos.le hK2
  have hα1 := alphaC_ge_one
  have hα0 : 0 ≤ alphaC := by linarith
  have hαm := alphaC_mul
  have hlam := lam_lt
  have hlam0 := lam_pos
  have hc7 : 0 < cc ^ (-7 : ℤ) := zpow_pos cc_pos _
  have hc9 := cc9_sub_pos
  have hlamdef : lam = cc ^ (-7 : ℤ) + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) / 3 := by
    unfold lam; ring
  intro r
  induction r with
  | zero =>
    intro _ st hInv
    simp only [Nat.sub_zero] at hInv ⊢
    have hp := pot_nonneg π J J st
    constructor
    · simp only [predictR, Alg.cost_pure, Nat.cast_zero, zero_mul, zero_add]
      exact mul_nonneg hK1 (mul_nonneg hα0 hp)
    · simp only [predictR, Alg.E_pure, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have := wrongCount_le_final G π hInv
      nlinarith
  | succ r ih =>
    intro hr st hInv
    have hjJ : J - (r + 1) < J := by omega
    have hj1 : J - (r + 1) + 1 = J - r := by omega
    obtain ⟨hLc, hLe⟩ := hL _ hjJ st hInv
    set j := J - (r + 1) with hj
    have hpot0 := pot_nonneg π J j st
    -- facts about each possible vote vector
    have hstep : ∀ h : Edge n → Bool,
        (st.step J j h).Inv G J (J - r) ∧
        pot π J (J - r) (st.step J j h)
          + ((wrongCommitted G π (st.step J j h) : ℝ) - wrongCommitted G π st)
          ≤ cc ^ (-7 : ℤ) * pot π J j st + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * wrongWt π J j st h ∧
        (wrongCommitted G π st : ℝ) ≤ wrongCommitted G π (st.step J j h) := by
      intro h
      have h1 := inv_step hInv h
      have h2 := pot_step_le G π hInv h
      rw [hj1] at h1 h2
      refine ⟨h1, h2, ?_⟩
      rw [wrongCommitted_step G π hInv h]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (st.live.filter fun e => ¬ staysLive J j st h e ∧
            decide (0 < newScore st h e) ≠ truth π e).card]
    have hih := ih (by omega)
    -- expectation of the next potential
    have hEpot : (L j st).E (ord π) (fun h => pot π J (J - r) (st.step J j h))
        ≤ lam * pot π J j st + κ * n := by
      calc (L j st).E (ord π) (fun h => pot π J (J - r) (st.step J j h))
          ≤ (L j st).E (ord π) (fun h => cc ^ (-7 : ℤ) * pot π J j st
              + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * wrongWt π J j st h) := by
            refine Alg.E_mono _ _ fun h _ => ?_
            obtain ⟨_, h2, h3⟩ := hstep h
            linarith
        _ = cc ^ (-7 : ℤ) * pot π J j st
              + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * (L j st).E (ord π) (wrongWt π J j st) := by
            rw [Alg.E_add, Alg.E_const, Alg.E_const_mul]
        _ ≤ cc ^ (-7 : ℤ) * pot π J j st
              + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * (pot π J j st / 3 + K2 * n) := by
            have := mul_le_mul_of_nonneg_left hLe hc9.le
            linarith
        _ = lam * pot π J j st + κ * n := by rw [hlamdef, hκ]; ring
    constructor
    · -- comparisons
      simp only [predictR]
      rw [Alg.cost_bind]
      have h1 : (L j st).E (ord π) (fun h => (predictR L J r (st.step J j h)).cost (ord π))
          ≤ (L j st).E (ord π) (fun h => K1 * (r * n * (1 + alphaC * κ))
              + K1 * alphaC * pot π J (J - r) (st.step J j h)) := by
        refine Alg.E_mono _ _ fun h _ => ?_
        have := (hih _ (hstep h).1).1
        linarith
      rw [Alg.E_add, Alg.E_const, Alg.E_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hEpot (mul_nonneg hK1 hα0)
      have h3 : K1 * (n + pot π J j st) + (K1 * (r * n * (1 + alphaC * κ))
          + K1 * alphaC * (lam * pot π J j st + κ * n))
          = K1 * (((r + 1 : ℕ) : ℝ) * n * (1 + alphaC * κ) + alphaC * pot π J j st) := by
        have : alphaC * lam = alphaC - 1 := by linarith
        push_cast
        linear_combination K1 * pot π J j st * this
      linarith
    · -- wrong labels
      simp only [predictR]
      rw [Alg.E_bind]
      have h1 : (L j st).E (ord π)
          (fun h => (predictR L J r (st.step J j h)).E (ord π) fun st' => (wrongCount G π st' : ℝ))
          ≤ (L j st).E (ord π) (fun h => ((wrongCommitted G π st : ℝ) + alphaC * κ * r * n)
              + alphaC * (cc ^ (-7 : ℤ) * pot π J j st
                + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * wrongWt π J j st h)) := by
        refine Alg.E_mono _ _ fun h _ => ?_
        have h4 := (hih _ (hstep h).1).2
        obtain ⟨_, h5, h6⟩ := hstep h
        have h7 : (wrongCommitted G π (st.step J j h) : ℝ) - wrongCommitted G π st
            ≤ alphaC * ((wrongCommitted G π (st.step J j h) : ℝ) - wrongCommitted G π st) := by
          nlinarith
        have h8 := mul_le_mul_of_nonneg_left h5 hα0
        linarith
      rw [Alg.E_add, Alg.E_const, Alg.E_const_mul, Alg.E_add, Alg.E_const, Alg.E_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hLe hc9.le
      have h3 := mul_le_mul_of_nonneg_left h2 hα0
      have h4 : alphaC * lam * pot π J j st ≤ alphaC * pot π J j st := by
        have : alphaC * lam ≤ alphaC := by nlinarith
        exact mul_le_mul_of_nonneg_right this hpot0
      have h5 : alphaC * (cc ^ (-7 : ℤ) * pot π J j st
          + (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * (pot π J j st / 3 + K2 * n))
          = alphaC * lam * pot π J j st + alphaC * κ * n := by
        rw [hlamdef, hκ]; ring
      push_cast
      nlinarith

/-- **Proposition 3.1** (the score window).  If in every round `j < J` and from every state
satisfying the invariant, the learner makes at most `K₁ (n + W_j)` comparisons in expectation
and its wrong votes have expected weight at most `W_j / 3 + K₂ n`, and if `W_0 ≤ n`, then the
prediction stage makes at most `K₁ (α + (1 + α κ) J) n` comparisons in expectation and the
prediction has at most `(α + α κ J) n` wrong labels in expectation, where `α = 1/(1 - λ)` and
`κ = (c^9 - c^{-7}) K₂`. -/
theorem score_window (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (L : Learner n)
    (J : ℕ) (K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hL : ∀ j, j < J → ∀ st : PState n, st.Inv G J j →
      (L j st).cost (ord π) ≤ K1 * (n + pot π J j st) ∧
      (L j st).E (ord π) (wrongWt π J j st) ≤ pot π J j st / 3 + K2 * n)
    (hW0 : pot π J 0 (PState.init G) ≤ n) :
    (predict L J G).cost (ord π)
        ≤ K1 * ((alphaC + (1 + alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2)) * J) * n) ∧
    (predict L J G).E (ord π) (fun st => (wrongCount G π st : ℝ))
        ≤ (alphaC + alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2) * J) * n := by
  have hInv : (PState.init G).Inv G J (J - J) := by
    refine ⟨Finset.Subset.refl _, fun e _ => ?_⟩
    simp [PState.init]
  obtain ⟨h1, h2⟩ := predictR_bounds G π L J K1 K2 hK1 hK2 hL J le_rfl _ hInv
  simp only [Nat.sub_self] at h1 h2
  have hα0 : 0 ≤ alphaC := by linarith [alphaC_ge_one]
  have hwc : wrongCommitted G π (PState.init G) = 0 := by
    simp [wrongCommitted, PState.init]
  have h3 := mul_le_mul_of_nonneg_left hW0 hα0
  constructor
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK1)
    linarith
  · refine h2.trans ?_
    rw [hwc]
    push_cast
    linarith

end GenSort
