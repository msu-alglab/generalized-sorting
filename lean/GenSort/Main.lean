import GenSort.Assembly
import GenSort.LowerBound.Main
import GenSort.Repair.Main
import GenSort.Learner.Fit
import GenSort.Learner.TabOf
import GenSort.Learner.TrainAll
import GenSort.Learner.Validate.Main
import GenSort.Learner.Lemma32
import GenSort.FairBits.Main
import GenSort.Extras.Prop112

/-!
# The results of the paper

Every proposition of `GenSort/Statements.lean` is proved here, by collecting the modules:

* `sortAlg G` — the algorithm of Theorem 1.1: prediction by scores with the learner of
  Section 7.2, followed by Algorithm R.
* `theorem_1_1`, `theorem_1_2`, `corollary_1_3` — the results of Section 1.
* `prediction_stage`, `lemma_3_2`, `theorem_8_1`, `lemma_9_1`, `theorem_1_1_fair`,
  `prediction_stage_fair`, `lemma_10_1`, `proposition_11_2` — the results of the later sections.
* `lemma_10_1_mix`, `theorem_1_2_mix`, `corollary_1_3_lower_mix` — the lower bounds for mixtures of
  trees, that is, for randomized algorithms whose runs are not bounded.
-/

namespace GenSort

/-- The learner of Section 7.2, assembled from the fit (Section 4.1), the copies (Section 4.2),
the training of a class (Section 5) and the validation scheme (Section 6). -/
noncomputable def theLearner {n : ℕ} (J : ℕ) : Learner n :=
  learnerOf tabOf fit train (fun _ _ _ _ _ _ => validate) J

/-- **The algorithm of Theorem 1.1**: the prediction stage with `J = ⌈log_c (2 + m/n)⌉` rounds of
the learner, followed by Algorithm R on the resulting prediction. -/
noncomputable def sortAlg {n : ℕ} (G : SimpleGraph (Fin n)) : Alg (Fin n) (Equiv.Perm (Fin n)) :=
  predict (theLearner (numRounds G)) (numRounds G) G >>= fun st => repair G st.pred

/-- **Lemma 3.2** (the learner). -/
theorem lemma_3_2 : Lemma_3_2 := by
  obtain ⟨K1, K2, hK1, hK2, h⟩ := lemma32Components
  refine ⟨K1, K2, hK1, hK2, fun n hn G J => ⟨theLearner J, ?_, ?_⟩⟩
  · intro j hj st hst
    exact (h n hn tabOf fit train (fun _ _ _ _ _ _ => validate) tabOf_spec fit_spec train_spec
      (fun _ _ _ _ _ _ => validate_spec) G J j hj st hst).1
  · intro π j hj st hst
    exact (h n hn tabOf fit train (fun _ _ _ _ _ _ => validate) tabOf_spec fit_spec train_spec
      (fun _ _ _ _ _ _ => validate_spec) G J j hj st hst).2 π

/-- **Theorem 8.1** (Algorithm R); see `repair`, `repair_legal`, `repair_spec`. -/
theorem theorem_8_1' : Theorem_8_1 := theorem_8_1

/-- **Theorem 1.1** (comparisons and correctness). -/
theorem theorem_1_1 : Theorem_1_1 := theorem_1_1_of lemma_3_2 theorem_8_1

/-- Theorem 1.1 for the explicit algorithm `sortAlg`: there is an absolute constant `C` such
that, for every graph on `n ≥ 2` vertices, `sortAlg G` makes only legal comparisons and, for
every order in which consecutive vertices are adjacent, outputs it on every run after at most
`C n log(2 + m/n)` comparisons in expectation. -/
theorem sortAlg_spec : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    (sortAlg G).Legal G.Adj ∧
    ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
      (∀ a ∈ (sortAlg G).outs (ord π), a = π) ∧
      (sortAlg G).cost (ord π) ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
  obtain ⟨K1, K2, hK1, hK2, h⟩ := lemma32Components
  refine ⟨sortConst K1 K2, fun n hn G => ?_⟩
  have hc := fun j hj st hst =>
    h n hn tabOf fit train (fun _ _ _ _ _ _ => validate) tabOf_spec fit_spec train_spec
      (fun _ _ _ _ _ _ => validate_spec) G (numRounds G) j hj st hst
  exact predict_then_repair hn G (theLearner (numRounds G)) (fun st => repair G st.pred)
    K1 K2 hK1 hK2 (fun j hj st hst => (hc j hj st hst).1)
    (fun π j hj st hst => (hc j hj st hst).2 π)
    (fun st => repair_legal G st.pred)
    (fun st π hπ =>
      have hs := repair_spec G st.pred (isPrediction_pred G st) π hπ
      ⟨hs.1, hs.2.1.trans hs.2.2⟩)

/-- **The prediction stage** (Sections 1.1 and 3), for an arbitrary total order. -/
theorem prediction_stage : Prediction_Stage := prediction_stage_of lemma_3_2

/-- **Theorem 1.2** (the lower bound); proved in `GenSort/LowerBound/Main.lean`. -/
theorem theorem_1_2' : Theorem_1_2 := theorem_1_2

/-- **Lemma 10.1**; proved in `GenSort/LowerBound/Kraft.lean`. -/
theorem lemma_10_1' : Lemma_10_1 := lemma_10_1

/-- **Corollary 1.3.** -/
theorem corollary_1_3 : Corollary_1_3 :=
  ⟨corollary_1_3_upper_of theorem_1_1, corollary_1_3_lower⟩

/-- **Lemma 9.1** (the limit on attempts); proved in `GenSort/FairBits/`. -/
theorem lemma_9_1' : Lemma_9_1 := lemma_9_1

/-- **Theorem 1.1 with fair random bits** (Section 9). -/
theorem theorem_1_1_fair : Theorem_1_1_fair := theorem_1_1_fair_of theorem_1_1

/-- **The prediction stage with fair random bits** (Lemma 9.1, last sentence). -/
theorem prediction_stage_fair : Prediction_Stage_fair := prediction_stage_fair_of prediction_stage

/-- **Lemma 10.1 for every randomized algorithm** (mixtures of trees). -/
theorem lemma_10_1_mix' : Lemma_10_1_mix := lemma_10_1_mix

/-- **Theorem 1.2 for every randomized algorithm** (mixtures of trees). -/
theorem theorem_1_2_mix' : Theorem_1_2_mix := theorem_1_2_mix

/-- **The lower half of Corollary 1.3 for every randomized algorithm** (mixtures of trees). -/
theorem corollary_1_3_lower_mix' : Corollary_1_3_lower_mix := corollary_1_3_lower_mix

/-- **Proposition 11.2**; proved in `GenSort/Extras/`. -/
theorem proposition_11_2' : Proposition_11_2 := proposition_11_2

end GenSort
