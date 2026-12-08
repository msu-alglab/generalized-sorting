import GenSort.Core.Alg
import GenSort.Core.Order

/-!
# Mixtures of comparison trees: randomized algorithms in full generality

An `Alg` tree is finite: its runs are bounded and its randomness is finitely branching.  A
randomized algorithm that halts on every run but whose runs are not bounded by a fixed tree (for
example one that repeats a rejection sampling step until it succeeds) is not of this form.  It
is, however, a probability distribution over finite trees: once all its random bits are fixed it
is a deterministic decision tree, and on the finitely many possible inputs this tree is finite.
So the lower bounds are also stated for mixtures `μ : PMF (Alg V α)`, which cover every
randomized comparison algorithm that halts on every run.  The expected number of comparisons of
a mixture may be infinite, so it is an extended nonnegative real.
-/

namespace GenSort

/-- The expected number of comparisons of a mixture of comparison trees. -/
noncomputable def mixCost {V α : Type} (μ : PMF (Alg V α)) (o : V → V → Bool) : ENNReal :=
  ∑' t, μ t * ENNReal.ofReal (t.cost o)

/-- A mixture outputs the hidden order on every run, for every order allowed by the promise. -/
def SortsMix {n : ℕ} (G : SimpleGraph (Fin n)) (μ : PMF (Alg (Fin n) (Equiv.Perm (Fin n)))) :
    Prop :=
  ∀ t ∈ μ.support, Sorts G t

end GenSort
