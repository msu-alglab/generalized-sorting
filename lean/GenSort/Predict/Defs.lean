import GenSort.Core.Sample
import GenSort.Core.Order
import GenSort.Statements

/-!
# Prediction by scores (Section 3): definitions

Every edge is stored with its reference orientation, as the pair `(x, y)` with `x < y`.
Its true label `y_e` is `+1` (here `true`) if `x ≺ y`.  A learner votes on all live edges in each
of `J` rounds; the votes are added to integer scores, and an edge whose score leaves the window
`|s| ≤ A_{j+1} = (J - j - 1)/8` is committed to the sign of its score.
-/

namespace GenSort

variable {n : ℕ}

/-- Ordered pairs of vertices; an edge is stored as the pair `(x, y)` with `x < y`. -/
abbrev Edge (n : ℕ) := Fin n × Fin n

open Classical in
/-- The edges of `G` in their reference orientation. -/
noncomputable def edgesOf (G : SimpleGraph (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- The constant `c = 33/32` of Section 3; `η = 8 ln c`, so `e^{η/8} = c`. -/
noncomputable def cc : ℝ := 33 / 32

/-- The number of rounds, `J = ⌈log_c (2 + m/n)⌉`. -/
noncomputable def numRounds (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.ceil (Real.logb cc (2 + (G.edgeSet.ncard : ℝ) / n))

/-- The state of the prediction stage. -/
structure PState (n : ℕ) where
  /-- The live (undecided) edges. -/
  live : Finset (Edge n)
  /-- The integer scores `s_e`. -/
  score : Edge n → ℤ
  /-- The labels of the committed edges (`true` is `+1`); live edges keep the label `true`. -/
  label : Edge n → Bool

/-- The true label `y_e` of an edge `(x, y)`: `true` iff `x ≺ y`. -/
def truth (π : Equiv.Perm (Fin n)) (e : Edge n) : Bool := ord π e.1 e.2

/-- `y_e s_e`. -/
def signedScore (π : Equiv.Perm (Fin n)) (st : PState n) (e : Edge n) : ℤ :=
  if truth π e then st.score e else -st.score e

/-- The weight `w_e = exp(-η (A_j + y_e s_e)) = c^{-(J - j) - 8 y_e s_e}` of an edge at the start
of round `j`. -/
noncomputable def wt (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) (e : Edge n) : ℝ :=
  cc ^ (-((J : ℤ) - j) - 8 * signedScore π st e)

/-- The potential `W_j`: the total weight of the live edges at the start of round `j`. -/
noncomputable def pot (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n) : ℝ :=
  ∑ e ∈ st.live, wt π J j st e

/-- The total weight of the live edges with a wrong vote. -/
noncomputable def wrongWt (π : Equiv.Perm (Fin n)) (J j : ℕ) (st : PState n)
    (h : Edge n → Bool) : ℝ :=
  ∑ e ∈ st.live.filter (fun e => h e ≠ truth π e), wt π J j st e

/-- A vote as an integer: `+1` or `-1`. -/
def voteVal (h : Edge n → Bool) (e : Edge n) : ℤ := if h e then 1 else -1

/-- The score of an edge after adding the vote. -/
def newScore (st : PState n) (h : Edge n → Bool) (e : Edge n) : ℤ := st.score e + voteVal h e

/-- A live edge stays live after round `j` if its new score is within the window
`|s'| ≤ A_{j+1} = (J - j - 1)/8`. -/
def staysLive (J j : ℕ) (st : PState n) (h : Edge n → Bool) (e : Edge n) : Prop :=
  8 * |newScore st h e| ≤ (J : ℤ) - j - 1

instance (J j : ℕ) (st : PState n) (h : Edge n → Bool) : DecidablePred (staysLive J j st h) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- One round: add the votes; commit the live edges whose score leaves the window to the sign of
their score. -/
def PState.step (J j : ℕ) (st : PState n) (h : Edge n → Bool) : PState n where
  live := st.live.filter (staysLive J j st h)
  score e := if e ∈ st.live then newScore st h e else st.score e
  label e := if e ∈ st.live ∧ ¬ staysLive J j st h e then decide (0 < newScore st h e)
    else st.label e

/-- The initial state: all edges live with score `0`.  Labels start as `+1`, so an edge that is
still live after the last round is labelled `+1`. -/
noncomputable def PState.init (G : SimpleGraph (Fin n)) : PState n where
  live := edgesOf G
  score _ := 0
  label _ := true

/-- The invariant at the start of round `j`: live edges are edges of `G` and have `|s_e| ≤ A_j`. -/
def PState.Inv (G : SimpleGraph (Fin n)) (J j : ℕ) (st : PState n) : Prop :=
  st.live ⊆ edgesOf G ∧ ∀ e ∈ st.live, 8 * |st.score e| ≤ (J : ℤ) - j

/-- A learner: in round `j`, from the current state, it votes on every edge (only the votes on
live edges are used). -/
abbrev Learner (n : ℕ) := ℕ → PState n → Alg (Fin n) (Edge n → Bool)

/-- The last `r` rounds of a prediction stage with `J` rounds. -/
def predictR (L : Learner n) (J : ℕ) : ℕ → PState n → Alg (Fin n) (PState n)
  | 0, st => pure st
  | r + 1, st => L (J - (r + 1)) st >>= fun h => predictR L J r (st.step J (J - (r + 1)) h)

/-- The prediction stage: `J` rounds from the initial state. -/
noncomputable def predict (L : Learner n) (J : ℕ) (G : SimpleGraph (Fin n)) :
    Alg (Fin n) (PState n) :=
  predictR L J J (PState.init G)

/-- The prediction given by the labels: `x` is predicted before `y`. -/
def PState.pred (st : PState n) : Fin n → Fin n → Bool :=
  fun x y => if x < y then st.label (x, y) else !st.label (y, x)

/-- The number of edges whose label is wrong. -/
noncomputable def wrongCount (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (st : PState n) :
    ℕ :=
  ((edgesOf G).filter fun e => st.label e ≠ truth π e).card

/-- The number of committed edges whose label is wrong. -/
noncomputable def wrongCommitted (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (st : PState n) : ℕ :=
  ((edgesOf G \ st.live).filter fun e => st.label e ≠ truth π e).card

end GenSort
