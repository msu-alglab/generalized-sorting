import GenSort.Learner.Weights

/-!
# Lemma 3.2 for a learner assembled from components: the statement

`Lemma32Components` says: there are absolute constants `K₁`, `K₂` such that the learner
`learnerOf tab fit train validate J`, built from any components that satisfy their
specifications, makes only legal comparisons, makes at most `K₁ (n + W_j)` comparisons in
expectation, and casts wrong votes of expected weight at most `W_j / 3 + K₂ n`, in every round
`j < J` and from every state that satisfies the invariant.
-/

namespace GenSort

/-- The requirement on the construction of copies: on a nonempty set of cells joining distinct
vertices, the table has these cells and capacity `D = ⌈f/n⌉`. -/
def TabSpec {n : ℕ} (tab : Finset (Cell n) → Table n) : Prop :=
  ∀ F : Finset (Cell n), F.Nonempty → (∀ cell ∈ F, cell.1 ≠ cell.2) →
    (tab F).F = F ∧ (tab F).D = (F.card + n - 1) / n

/-- Lemma 3.2 for the learner assembled from components that satisfy their specifications. -/
def Lemma32Components : Prop :=
  ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ (tab : Finset (Cell n) → Table n)
      (fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n)))
      (train : Table n → ℕ → Alg (Fin n) (TrainOut n))
      (validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
        VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)),
      TabSpec tab → FitSpec fit → TrainSpec train →
      (∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
        ValidateSpec (validate Grp Nd)) →
      ∀ (G : SimpleGraph (Fin n)) (J : ℕ) (j : ℕ), j < J → ∀ st : PState n, st.Inv G J j →
        (learnerOf tab fit train validate J j st).Legal G.Adj ∧
        ∀ π : Equiv.Perm (Fin n),
          (learnerOf tab fit train validate J j st).cost (ord π) ≤ K1 * (n + pot π J j st) ∧
          (learnerOf tab fit train validate J j st).E (ord π) (wrongWt π J j st)
            ≤ pot π J j st / 3 + K2 * n

end GenSort
