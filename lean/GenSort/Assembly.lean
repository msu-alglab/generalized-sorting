import GenSort.Predict.Rounds

/-!
# Section 9: Theorem 1.1 from Lemma 3.2 and Theorem 8.1

The algorithm runs the prediction stage of Section 3 with the learner of Lemma 3.2 and then
Algorithm R on the resulting prediction.  This file proves that Lemma 3.2 and Theorem 8.1
together imply Theorem 1.1 (comparison bound and correctness) and the upper half of
Corollary 1.3.
-/

namespace GenSort

/-- **Lemma 3.2** (the learner): there are absolute constants `K₁`, `K₂` and, for every graph
and number of rounds, a learner that, in every round and from every state satisfying the
invariant, makes only legal comparisons, makes at most `K₁ (n + W_j)` comparisons in
expectation and casts wrong votes of expected weight at most `W_j / 3 + K₂ n`.  The hidden
order `π` is an arbitrary order here: the prediction stage does not use that consecutive
vertices are adjacent. -/
def Lemma_3_2 : Prop :=
  ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ n : ℕ, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) (J : ℕ),
    ∃ L : Learner n, (∀ j, j < J → ∀ st : PState n, st.Inv G J j → (L j st).Legal G.Adj) ∧
      ∀ (π : Equiv.Perm (Fin n)) (j : ℕ), j < J → ∀ st : PState n, st.Inv G J j →
        (L j st).cost (ord π) ≤ K1 * (n + pot π J j st) ∧
        (L j st).E (ord π) (wrongWt π J j st) ≤ pot π J j st / 3 + K2 * n

theorem log_two_add_ge_half {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ Real.log (2 + x) := by
  have h1 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  linarith

/-- The constant of Theorem 1.1 in terms of the constants `K₁`, `K₂` of the learner. -/
noncomputable def sortConst (K1 K2 : ℝ) : ℝ :=
  K1 * (2 * alphaC + 35 * (1 + alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2)))
    + 2 * (2 * alphaC + 35 * (alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2))) + 13

/-- The prediction stage with a learner as in Lemma 3.2: `O(n log(2 + m/n))` comparisons and
wrong labels in expectation, for every order `π`. -/
theorem predict_bounds {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (L : Learner n)
    (K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (π : Equiv.Perm (Fin n))
    (hLspec : ∀ j, j < numRounds G → ∀ st : PState n, st.Inv G (numRounds G) j →
      (L j st).cost (ord π) ≤ K1 * (n + pot π (numRounds G) j st) ∧
      (L j st).E (ord π) (wrongWt π (numRounds G) j st)
        ≤ pot π (numRounds G) j st / 3 + K2 * n) :
    (predict L (numRounds G) G).cost (ord π)
        ≤ K1 * (2 * alphaC + 35 * (1 + alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2))) * n
          * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) ∧
    (predict L (numRounds G) G).E (ord π) (fun st => (wrongCount G π st : ℝ))
        ≤ (2 * alphaC + 35 * (alphaC * ((cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2))) * n
          * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
  set κ : ℝ := (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2 with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg cc9_sub_pos.le hK2
  have hα1 := alphaC_ge_one
  have hα0 : 0 ≤ alphaC := by linarith
  set J := numRounds G with hJ
  set m : ℝ := (G.edgeSet.ncard : ℝ) with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn : 0 ≤ m / n := by positivity
  set Lg : ℝ := Real.log (2 + m / n) with hLg
  have hLg2 : 1 / 2 ≤ Lg := log_two_add_ge_half hmn
  have hJle : (J : ℝ) ≤ 35 * Lg := by
    have := numRounds_le G
    rw [← hm, ← hLg, ← hJ] at this
    linarith
  obtain ⟨hcost, herr⟩ := score_window G π L J K1 K2 hK1 hK2 hLspec (pot_init_le G π)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have e1 : K1 * ((alphaC + (1 + alphaC * κ) * J) * n)
      ≤ K1 * (2 * alphaC + 35 * (1 + alphaC * κ)) * n * Lg := by
    have h1 : (alphaC + (1 + alphaC * κ) * J) * n
        ≤ (2 * alphaC + 35 * (1 + alphaC * κ)) * n * Lg := by
      have ha : alphaC * n ≤ 2 * alphaC * n * Lg := by nlinarith [mul_nonneg hα0 hn0.le]
      have hb : (1 + alphaC * κ) * J * n ≤ 35 * (1 + alphaC * κ) * n * Lg := by
        have : 0 ≤ (1 + alphaC * κ) * n := by positivity
        nlinarith
      nlinarith
    calc K1 * ((alphaC + (1 + alphaC * κ) * J) * n)
        ≤ K1 * ((2 * alphaC + 35 * (1 + alphaC * κ)) * n * Lg) :=
          mul_le_mul_of_nonneg_left h1 hK1
      _ = _ := by ring
  have e2 : (alphaC + alphaC * κ * J) * n ≤ (2 * alphaC + 35 * (alphaC * κ)) * n * Lg := by
    have ha : alphaC * n ≤ 2 * alphaC * n * Lg := by nlinarith [mul_nonneg hα0 hn0.le]
    have hb : alphaC * κ * J * n ≤ 35 * (alphaC * κ) * n * Lg := by
      have : 0 ≤ alphaC * κ * n := by positivity
      nlinarith
    nlinarith
  exact ⟨hcost.trans e1, herr.trans e2⟩

/-- **Section 9, comparisons.**  The prediction stage with a learner as in Lemma 3.2, followed
by a repair as in Theorem 8.1, sorts with `O(n log(2 + m/n))` expected comparisons. -/
theorem predict_then_repair {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (L : Learner n)
    (R : PState n → Alg (Fin n) (Equiv.Perm (Fin n))) (K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hLlegal : ∀ j, j < numRounds G → ∀ st : PState n, st.Inv G (numRounds G) j →
      (L j st).Legal G.Adj)
    (hLspec : ∀ (π : Equiv.Perm (Fin n)) (j : ℕ), j < numRounds G → ∀ st : PState n,
      st.Inv G (numRounds G) j →
      (L j st).cost (ord π) ≤ K1 * (n + pot π (numRounds G) j st) ∧
      (L j st).E (ord π) (wrongWt π (numRounds G) j st)
        ≤ pot π (numRounds G) j st / 3 + K2 * n)
    (hRlegal : ∀ st, (R st).Legal G.Adj)
    (hRspec : ∀ st (π : Equiv.Perm (Fin n)), IsHamOrder G π →
      (∀ a ∈ (R st).outs (ord π), a = π) ∧
      (R st).cost (ord π) ≤ 2 * numWrong G st.pred π + 4 * n
        + 5 * n * Real.log (1 + (G.edgeSet.ncard : ℝ) / n)) :
    (predict L (numRounds G) G >>= R).Legal G.Adj ∧
    ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
      (∀ a ∈ (predict L (numRounds G) G >>= R).outs (ord π), a = π) ∧
      (predict L (numRounds G) G >>= R).cost (ord π)
        ≤ sortConst K1 K2 * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
  refine ⟨Alg.legal_bind (predict_legal L _ hLlegal) hRlegal, fun π hπ => ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨st, _, hst⟩ := (Alg.mem_outs_bind _).1 ha
    exact (hRspec st π hπ).1 a hst
  · obtain ⟨hcost, herr⟩ := predict_bounds hn G L K1 K2 hK1 hK2 π (hLspec π)
    set J := numRounds G with hJ
    set m : ℝ := (G.edgeSet.ncard : ℝ) with hm
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmn : 0 ≤ m / n := by positivity
    set Lg : ℝ := Real.log (2 + m / n) with hLg
    have hLg2 : 1 / 2 ≤ Lg := log_two_add_ge_half hmn
    have hlog1 : Real.log (1 + m / n) ≤ Lg :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Alg.cost_bind]
    have hR : (predict L J G).E (ord π) (fun st => (R st).cost (ord π))
        ≤ (predict L J G).E (ord π) (fun st => 2 * (wrongCount G π st : ℝ)
            + (4 * n + 5 * n * Real.log (1 + m / n))) := by
      refine Alg.E_mono _ _ fun st _ => ?_
      obtain ⟨_, h1⟩ := hRspec st π hπ
      have h3 : (numWrong G st.pred π : ℝ) ≤ wrongCount G π st := by
        exact_mod_cast numWrong_pred_le G π st
      linarith
    rw [Alg.E_add, Alg.E_const, Alg.E_const_mul] at hR
    have e3 : 4 * (n : ℝ) + 5 * n * Real.log (1 + m / n) ≤ 13 * n * Lg := by
      have h1 : 4 * (n : ℝ) ≤ 8 * n * Lg := by nlinarith
      have h2 : 5 * (n : ℝ) * Real.log (1 + m / n) ≤ 5 * n * Lg := by
        have : 0 ≤ 5 * (n : ℝ) := by positivity
        nlinarith
      linarith
    unfold sortConst
    nlinarith

/-- Theorem 1.1 follows from Lemma 3.2 and Theorem 8.1. -/
theorem theorem_1_1_of (h32 : Lemma_3_2) (h81 : Theorem_8_1) : Theorem_1_1 := by
  obtain ⟨K1, K2, hK1, hK2, hL⟩ := h32
  refine ⟨sortConst K1 K2, fun n hn G => ?_⟩
  obtain ⟨L, hLlegal, hLspec⟩ := hL n hn G (numRounds G)
  have hrep := fun st : PState n => h81 n G st.pred (isPrediction_pred G st)
  choose R hRlegal hRspec using hrep
  have h := predict_then_repair hn G L R K1 K2 hK1 hK2 hLlegal hLspec hRlegal
    (fun st π hπ => ⟨(hRspec st π hπ).1, (hRspec st π hπ).2.1.trans (hRspec st π hπ).2.2⟩)
  exact ⟨_, h.1, h.2⟩

/-- The prediction stage (Sections 1.1 and 3) follows from Lemma 3.2 alone. -/
theorem prediction_stage_of (h32 : Lemma_3_2) : Prediction_Stage := by
  obtain ⟨K1, K2, hK1, hK2, hL⟩ := h32
  set κ : ℝ := (cc ^ (9 : ℤ) - cc ^ (-7 : ℤ)) * K2 with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg cc9_sub_pos.le hK2
  have hα0 : 0 ≤ alphaC := by linarith [alphaC_ge_one]
  refine ⟨K1 * (2 * alphaC + 35 * (1 + alphaC * κ)) + (2 * alphaC + 35 * (alphaC * κ)),
    fun n hn G => ?_⟩
  obtain ⟨L, hLlegal, hLspec⟩ := hL n hn G (numRounds G)
  refine ⟨PState.pred <$> predict L (numRounds G) G,
    Alg.legal_map _ (predict_legal L _ hLlegal), fun π => ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    rw [Alg.outs_map] at hp
    obtain ⟨st, _, rfl⟩ := hp
    exact isPrediction_pred G st
  · obtain ⟨hcost, _⟩ := predict_bounds hn G L K1 K2 hK1 hK2 π (hLspec π)
    rw [Alg.cost_map]
    refine hcost.trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hLg : 0 ≤ Real.log (2 + (G.edgeSet.ncard : ℝ) / n) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) / n := by positivity
                          linarith)
    have : 0 ≤ (2 * alphaC + 35 * (alphaC * κ)) * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
      positivity
    nlinarith
  · obtain ⟨_, herr⟩ := predict_bounds hn G L K1 K2 hK1 hK2 π (hLspec π)
    rw [Alg.E_map]
    have h1 : (predict L (numRounds G) G).E (ord π) (fun st => (numWrong G st.pred π : ℝ))
        ≤ (predict L (numRounds G) G).E (ord π) (fun st => (wrongCount G π st : ℝ)) :=
      Alg.E_mono _ _ fun st _ => by exact_mod_cast numWrong_pred_le G π st
    refine h1.trans (herr.trans ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hLg : 0 ≤ Real.log (2 + (G.edgeSet.ncard : ℝ) / n) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) / n := by positivity
                          linarith)
    have : 0 ≤ K1 * (2 * alphaC + 35 * (1 + alphaC * κ)) * n
        * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by positivity
    nlinarith

theorem edgeSet_ncard_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n * n := by
  rw [← card_edgesOf]
  calc (edgesOf G).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
    _ = n * n := by simp

/-- The upper half of Corollary 1.3 follows from Theorem 1.1, as `m < n²`. -/
theorem corollary_1_3_upper_of (h : Theorem_1_1) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
      ∃ t : Alg (Fin n) (Equiv.Perm (Fin n)),
        t.Legal G.Adj ∧
        ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
          (∀ a ∈ t.outs (ord π), a = π) ∧ t.cost (ord π) ≤ C * n * Real.log n := by
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * max C 0, fun n hn G => ?_⟩
  obtain ⟨t, htl, ht⟩ := hC n hn G
  refine ⟨t, htl, fun π hπ => ⟨(ht π hπ).1, (ht π hπ).2.trans ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm : (G.edgeSet.ncard : ℝ) ≤ n * n := by exact_mod_cast edgeSet_ncard_le_sq G
  have hmn : (G.edgeSet.ncard : ℝ) / n ≤ n := by
    rw [div_le_iff₀ hn0]; exact hm
  have hmn0 : 0 ≤ (G.edgeSet.ncard : ℝ) / n := by positivity
  have hlog : Real.log (2 + (G.edgeSet.ncard : ℝ) / n) ≤ 2 * Real.log n := by
    have h1 : 2 + (G.edgeSet.ncard : ℝ) / n ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 + (G.edgeSet.ncard : ℝ) / n) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) h1
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := Real.log_nonneg (by linarith)
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  calc C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n)
      ≤ max C 0 * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
        have : 0 ≤ (n : ℝ) * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by positivity
        nlinarith
    _ ≤ max C 0 * n * (2 * Real.log n) := by
        have : 0 ≤ max C 0 * n := by positivity
        exact mul_le_mul_of_nonneg_left hlog this
    _ = 2 * max C 0 * n * Real.log n := by ring

end GenSort
