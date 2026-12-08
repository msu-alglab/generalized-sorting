import GenSort.FairBits.Limit
import GenSort.FairBits.Fallback
import GenSort.Assembly

/-!
# Section 9: fair random bits with a limit on attempts

* `lemma_9_1 : Lemma_9_1` (in `GenSort/FairBits/Limit.lean`): `Alg.limit b fb t` runs the
  randomized comparison tree `t` with fair coin flips only, by rejection sampling with a limit
  of `b` attempts per draw and the fallback `fb`.  If `(M + 1)(R + 1) ≤ 2ᵇ`, the limit adds less
  than one comparison in expectation, and it does not increase the expectation of a nonnegative
  quantity that vanishes on the outputs of the fallback.
* `theorem_1_1_fair_of`: Theorem 1.1 with fair random bits follows from Theorem 1.1, with the
  fallback `compareAll G` that compares all `m` edges and outputs the order they determine.
* `prediction_stage_fair_of`: the prediction stage with fair random bits follows from the
  prediction stage, with the fallback `compareAllDirs G` that compares all `m` edges and outputs
  their true directions.

The construction (the paper's): a draw below `U = n + 1` reads `⌈log₂ U⌉` fair bits
(`Alg.coins`) and accepts their value if it is less than `U` (`Alg.attempt`); at most
`b = ⌈log₂ ((m + 1)(R + 1))⌉` attempts are allowed per draw (`Alg.sampler`, `Alg.limit`), where
`m` bounds the comparisons of the fallback and `R` the number of draws on a run.
-/

namespace GenSort

/-- One more comparison is absorbed by the constant, as `n log(2 + m/n) ≥ 1` for `n ≥ 2`. -/
theorem add_one_le_const_mul {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (C : ℝ) :
    C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) + 1
      ≤ (max C 0 + 1) * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn : 0 ≤ (G.edgeSet.ncard : ℝ) / n := by positivity
  have hL := log_two_add_ge_half hmn
  set L : ℝ := Real.log (2 + (G.edgeSet.ncard : ℝ) / n) with hLdef
  have hnL : 1 ≤ (n : ℝ) * L := by nlinarith
  have hCC : C ≤ max C 0 := le_max_left _ _
  have h3 := mul_le_mul_of_nonneg_right hCC (by linarith : (0 : ℝ) ≤ (n : ℝ) * L)
  calc C * n * L + 1 ≤ max C 0 * (n * L) + n * L := by linarith
    _ = (max C 0 + 1) * n * L := by ring

/-- **Theorem 1.1 with fair random bits** follows from Theorem 1.1: apply the limit on attempts
(Lemma 9.1) with `b = ⌈log₂ ((m + 1)(R + 1))⌉` and the fallback that compares all edges.  The
additional comparison is absorbed by the constant. -/
theorem theorem_1_1_fair_of (h : Theorem_1_1) : Theorem_1_1_fair := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 + 1, fun n hn G => ?_⟩
  obtain ⟨t, htl, ht⟩ := hC n hn G
  obtain ⟨hfair, hlegal, houts, hcost, -⟩ :=
    lemma_9_1 (Fin n) (Equiv.Perm (Fin n)) t (compareAll G) G.edgeSet.ncard _
      (compareAll_fairBits G) (le_two_pow_clog_attempts G.edgeSet.ncard t.depthRand)
  refine ⟨_, hfair, hlegal G.Adj htl (compareAll_legal G), fun π hπ => ⟨fun a ha => ?_, ?_⟩⟩
  · rcases houts (ord π) ha with h1 | h1
    · exact (ht π hπ).1 a h1
    · exact compareAll_outs hπ a h1
  · have h1 := hcost (ord π) (compareAll_maxCost_le G (ord π))
    have h2 := (ht π hπ).2
    have h3 := add_one_le_const_mul hn G C
    linarith

/-- **The prediction stage with fair random bits** follows from the prediction stage: apply the
limit on attempts (Lemma 9.1) with `b = ⌈log₂ ((m + 1)(R + 1))⌉` and the fallback that compares
all edges and outputs their true directions.  An abandoned run has no wrong prediction, so the
limit does not increase the expected number of wrong predictions; this holds for every order
`π`, with no assumption on consecutive vertices. -/
theorem prediction_stage_fair_of (h : Prediction_Stage) : Prediction_Stage_fair := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 + 1, fun n hn G => ?_⟩
  obtain ⟨t, htl, ht⟩ := hC n hn G
  obtain ⟨hfair, hlegal, houts, hcost, hE⟩ :=
    lemma_9_1 (Fin n) (Fin n → Fin n → Bool) t (compareAllDirs G) G.edgeSet.ncard _
      (compareAllDirs_fairBits G) (le_two_pow_clog_attempts G.edgeSet.ncard t.depthRand)
  refine ⟨_, hfair, hlegal G.Adj htl (compareAllDirs_legal G), fun π => ?_⟩
  obtain ⟨hpred, hc, hw⟩ := ht π
  have h3 := add_one_le_const_mul hn G C
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rcases houts (ord π) hp with h1 | h1
    · exact hpred p h1
    · exact compareAllDirs_isPrediction G (ord π) p h1
  · have h1 := hcost (ord π) (compareAllDirs_maxCost_le G (ord π))
    linarith
  · have h1 := hE (ord π) (fun p => (numWrong G p π : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun p hp => by rw [compareAllDirs_numWrong G π p hp, Nat.cast_zero])
    linarith

end GenSort
