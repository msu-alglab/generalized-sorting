import GenSort.Predict.ScoreWindow

/-!
# The prediction stage: the number of rounds, the initial potential, and the prediction

The remaining facts of Section 3: `J ≤ 1 + 33 ln(2 + m/n)`, `W_0 = m c^{-J} ≤ n`, and the
translation between wrong labels and wrong edges of the prediction.
-/

namespace GenSort

variable {n : ℕ}

theorem mem_edgesOf {G : SimpleGraph (Fin n)} {e : Edge n} :
    e ∈ edgesOf G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  classical
  simp [edgesOf]

/-- The reference-oriented edges are in bijection with the edges of `G`. -/
theorem card_edgesOf (G : SimpleGraph (Fin n)) : (edgesOf G).card = G.edgeSet.ncard := by
  classical
  have himg : G.edgeSet = (fun e : Edge n => s(e.1, e.2)) '' (edgesOf G : Set (Edge n)) := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Finset.mem_coe, mem_edgesOf, Prod.exists,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · intro h
        rcases lt_trichotomy x y with hxy | hxy | hxy
        · exact ⟨x, y, ⟨hxy, h⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact absurd (hxy ▸ h) (G.loopless.irrefl _)
        · exact ⟨y, x, ⟨hxy, h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨a, b, ⟨_, hab⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact hab
        · exact hab.symm
  have hinj : Set.InjOn (fun e : Edge n => s(e.1, e.2)) (edgesOf G : Set (Edge n)) := by
    intro e he e' he' h
    simp only [Finset.mem_coe, mem_edgesOf] at he he'
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have h3 := he.1
      rw [h1, h2] at h3
      exact lt_asymm h3 he'.1
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset]

theorem edgeSet_ncard_zero_of_n_zero (G : SimpleGraph (Fin 0)) : G.edgeSet.ncard = 0 := by
  rw [← card_edgesOf]
  exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e => e.1.elim0)

/-- `c^J ≥ 2 + m/n`. -/
theorem le_cc_pow_numRounds (G : SimpleGraph (Fin n)) :
    2 + (G.edgeSet.ncard : ℝ) / n ≤ cc ^ numRounds G := by
  have hx : (0 : ℝ) < 2 + (G.edgeSet.ncard : ℝ) / n := by positivity
  have h := Nat.le_ceil (Real.logb cc (2 + (G.edgeSet.ncard : ℝ) / n))
  rw [Real.logb_le_iff_le_rpow one_lt_cc hx, Real.rpow_natCast] at h
  exact h

/-- `W_0 = m c^{-J} ≤ n`. -/
theorem pot_init_le (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    pot π (numRounds G) 0 (PState.init G) ≤ n := by
  have hwt : ∀ e, wt π (numRounds G) 0 (PState.init G) e = (cc ^ numRounds G)⁻¹ := by
    intro e
    simp [wt, signedScore, PState.init, zpow_neg]
  rw [pot]
  simp only [hwt, Finset.sum_const, nsmul_eq_mul]
  show ((edgesOf G).card : ℝ) * (cc ^ numRounds G)⁻¹ ≤ n
  rw [card_edgesOf]
  have hpow : (0 : ℝ) < cc ^ numRounds G := pow_pos cc_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hpow]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [edgeSet_ncard_zero_of_n_zero]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := le_cc_pow_numRounds G
    have h2 : (G.edgeSet.ncard : ℝ) / n ≤ cc ^ numRounds G := by linarith
    rw [div_le_iff₀ hn'] at h2
    linarith

theorem log_cc_ge : 1 / 33 ≤ Real.log cc := by
  have h := Real.one_sub_inv_le_log_of_pos cc_pos
  have : 1 - cc⁻¹ = 1 / 33 := by norm_num [cc]
  linarith

/-- `J ≤ 1 + 33 ln(2 + m/n)`. -/
theorem numRounds_le (G : SimpleGraph (Fin n)) :
    (numRounds G : ℝ) ≤ 1 + 33 * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
  have hx : (1 : ℝ) ≤ 2 + (G.edgeSet.ncard : ℝ) / n := by
    have : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) / n := by positivity
    linarith
  have hlogx : 0 ≤ Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := Real.log_nonneg hx
  have hlc := log_cc_ge
  have hlc0 : 0 < Real.log cc := by linarith
  have hlogb : 0 ≤ Real.logb cc (2 + (G.edgeSet.ncard : ℝ) / n) :=
    div_nonneg hlogx hlc0.le
  have h1 := Nat.ceil_lt_add_one hlogb
  have h2 : Real.logb cc (2 + (G.edgeSet.ncard : ℝ) / n)
      ≤ 33 * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
    rw [Real.logb, div_le_iff₀ hlc0]
    nlinarith
  unfold numRounds
  linarith

/-! ### The prediction -/

theorem isPrediction_pred (G : SimpleGraph (Fin n)) (st : PState n) : IsPrediction G st.pred := by
  intro x y hxy
  have hne : x ≠ y := G.ne_of_adj hxy
  simp only [PState.pred]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

/-- The number of wrong edges of the prediction is at most the number of wrong labels. -/
theorem numWrong_pred_le (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (st : PState n) :
    numWrong G st.pred π ≤ wrongCount G π st := by
  classical
  unfold numWrong wrongCount
  set S : Set (Edge n) := {e | G.Adj e.1 e.2 ∧ π e.1 < π e.2 ∧ st.pred e.1 e.2 = false} with hS
  set φ : Edge n → Edge n := fun e => if e.1 < e.2 then e else e.swap with hφ
  have hmaps : ∀ e ∈ S, φ e ∈ ((edgesOf G).filter fun e => st.label e ≠ truth π e) := by
    rintro ⟨x, y⟩ ⟨hadj, hπ, hp⟩
    simp only at hadj hπ hp
    have hne : x ≠ y := G.ne_of_adj hadj
    by_cases hxy : x < y
    · have hφe : φ (x, y) = (x, y) := by simp [hφ, hxy]
      rw [hφe, Finset.mem_filter, mem_edgesOf]
      refine ⟨⟨hxy, hadj⟩, ?_⟩
      simp only [PState.pred, hxy, ite_true] at hp
      simp [hp, truth, ord, hπ]
    · have hyx : y < x := lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm hne)
      have hφe : φ (x, y) = (y, x) := by simp [hφ, hxy]
      rw [hφe, Finset.mem_filter, mem_edgesOf]
      refine ⟨⟨hyx, hadj.symm⟩, ?_⟩
      simp only [PState.pred, hxy, ite_false, Bool.not_eq_false'] at hp
      simp [hp, truth, ord, not_lt.2 hπ.le]
  have hinj : Set.InjOn φ S := by
    rintro ⟨x, y⟩ ⟨_, hπ, _⟩ ⟨x', y'⟩ ⟨_, hπ', _⟩ h
    simp only at hπ hπ'
    simp only [hφ] at h
    by_cases hxy : x < y <;> by_cases hxy' : x' < y'
    · simpa [hxy, hxy'] using h
    · simp only [hxy, hxy', ite_true, ite_false, Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd hπ (lt_asymm hπ')
    · simp only [hxy, hxy', ite_true, ite_false, Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd hπ (lt_asymm hπ')
    · simp only [hxy, hxy', ite_false, Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hfin : (↑((edgesOf G).filter fun e => st.label e ≠ truth π e) : Set (Edge n)).Finite :=
    Finset.finite_toSet _
  have := Set.ncard_le_ncard_of_injOn φ (fun e he => Finset.mem_coe.2 (hmaps e he)) hinj hfin
  rwa [Set.ncard_coe_finset] at this

theorem inv_init (G : SimpleGraph (Fin n)) (J : ℕ) : (PState.init G).Inv G J 0 := by
  refine ⟨Finset.Subset.refl _, fun e _ => ?_⟩
  simp [PState.init]

/-- If the learner makes only legal comparisons from every state satisfying the invariant, the
prediction stage makes only legal comparisons. -/
theorem predictR_legal {G : SimpleGraph (Fin n)} (L : Learner n) (J : ℕ)
    (hL : ∀ j, j < J → ∀ st : PState n, st.Inv G J j → (L j st).Legal G.Adj) :
    ∀ r, r ≤ J → ∀ st : PState n, st.Inv G J (J - r) → (predictR L J r st).Legal G.Adj := by
  intro r
  induction r with
  | zero => intro _ st _; trivial
  | succ r ih =>
    intro hr st hInv
    refine Alg.legal_bind (hL _ (by omega) st hInv) fun h => ih (by omega) _ ?_
    have h1 := inv_step hInv h
    have h2 : J - (r + 1) + 1 = J - r := by omega
    rwa [h2] at h1

theorem predict_legal {G : SimpleGraph (Fin n)} (L : Learner n) (J : ℕ)
    (hL : ∀ j, j < J → ∀ st : PState n, st.Inv G J j → (L j st).Legal G.Adj) :
    (predict L J G).Legal G.Adj := by
  refine predictR_legal L J hL J le_rfl _ ?_
  have := inv_init G J
  simpa using this

end GenSort
