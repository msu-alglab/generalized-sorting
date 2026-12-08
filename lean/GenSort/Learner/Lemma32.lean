import GenSort.Learner.Lemma32Cost

/-!
# Lemma 3.2 for the learner assembled from its components (Section 7.2)

`GenSort.lemma32Components : Lemma32Components`: for components that satisfy `TabSpec`, `FitSpec`,
`TrainSpec` and `ValidateSpec`, the learner `learnerOf tab fit train validate J` makes only legal
comparisons, at most `K₁ (n + W_j)` of them in expectation, and casts wrong votes of expected
weight at most `W_j / 3 + K₂ n`.

The proof is spread over the files `Lemma32Class` (arithmetic of a class), `Lemma32Sys` (the two
systems), `Lemma32Point` (the wrong weight for fixed random choices), `Lemma32Val` (expectation
over the validations), `Lemma32Exp` (expectation over the trainings and the fit) and
`Lemma32Cost` (comparisons).  This file adds legality and puts the three parts together.
-/

namespace GenSort

namespace L32

variable {n : ℕ} {c : Round n} {G : SimpleGraph (Fin n)} {tab : Finset (Cell n) → Table n}
  {fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n))}
  {train : Table n → ℕ → Alg (Fin n) (TrainOut n)}
  {validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
    VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)}

/-! ### Legality -/

/-- The trainings only compare cells of the residual tables, which are edges. -/
theorem legal_trainFam (htrain : TrainSpec train) (htab : TabSpec tab)
    (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n)) (i : Fin c.K) :
    (trainFam c tab train P i).Legal G.Adj := by
  by_cases ht : c.treated tab P i
  · rw [trainFam_pos ht]
    have hT := treated_facts htab hInv ht
    refine htrain.legal _ _ G.Adj fun cell hcell => ?_
    rw [hT.F_eq] at hcell
    exact (Round.Fc_spec hInv P i cell hcell).2.1
  · rw [trainFam_neg ht]
    exact Alg.legal_pure _ _

/-- The part of a round after the fit makes only legal comparisons.  The two systems are well
formed for every value of `outs`, so every branch of the tree is covered. -/
theorem legal_afterFit
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j)
    (P : Equiv.Perm (Fin n)) : (c.afterFit tab train validate P).Legal G.Adj := by
  rw [afterFit_eq]
  refine Alg.legal_bind (Alg.legal_piFin _ _ fun i => legal_trainFam htrain htab hInv P i)
    fun outs => ?_
  refine Alg.legal_bind ((hval c.GN c.GN).legal _ _ _ (sysM_WF htab hInv P outs)) fun mM => ?_
  refine Alg.legal_bind ((hval c.GN c.GN).legal _ _ _ (sysF_WF htab hInv P outs)) fun mF => ?_
  exact Alg.legal_pure _ _

/-- **Lemma 3.2, legality**: a round of the learner only compares adjacent vertices. -/
theorem legal_learnerRound (hfit : FitSpec fit)
    (hval : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      ValidateSpec (validate Grp Nd))
    (htrain : TrainSpec train) (htab : TabSpec tab) (hInv : c.st.Inv G c.J c.j) :
    (c.learnerRound tab fit train validate).Legal G.Adj := by
  unfold Round.learnerRound
  refine Alg.legal_bind (hfit.legal _ _ G.Adj fun e he => ?_)
    fun P => legal_afterFit hval htrain htab hInv P
  exact (mem_edgesOf.1 (hInv.1 he)).2

end L32

/-- **Lemma 3.2 for the learner assembled from components that satisfy their specifications.**
The constants are `K₁ = C_fit + 9 (9 + 2h₀ + 2/τ) + 2h + 1` and
`K₂ = 9 (C₁ + D* + 2(h + 1) h₀ + 2(h + 1)/τ)` with `C₁ = 6 C₀/τ + 32`. -/
theorem lemma32Components : Lemma32Components := by
  refine ⟨L32.K1, L32.K2, L32.K1_nonneg, L32.K2_nonneg, ?_⟩
  intro n _ tab fit train validate htab hfit htrain hval G J j hj st hInv
  have hInv' : (Round.mk J j st).st.Inv G (Round.mk J j st).J (Round.mk J j st).j := hInv
  have hj' : (Round.mk J j st).j ≤ (Round.mk J j st).J := hj.le
  refine ⟨L32.legal_learnerRound hfit hval htrain htab hInv', fun π => ⟨?_, ?_⟩⟩
  · exact L32.cost_learnerRound_le hfit hval htrain htab hInv' hj' π
  · exact L32.E_learnerRound_le hfit hval htrain htab hInv' hj' π

end GenSort
