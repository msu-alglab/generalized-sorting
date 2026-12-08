import GenSort.Learner.Validate.Cost
import GenSort.Learner.Validate.Light
import GenSort.Learner.Validate.Heavy

/-!
# The validation scheme of Section 6: `validate` satisfies `ValidateSpec`

* `validate` (defined in `Defs.lean`): first validation, second validation, deployment.
* `validate_spec`: Lemma 6.1 (`light`, `heavy`), Lemma 6.2 (`cost`), and legality.

The files of this directory:

* `Prob.lean`   general lemmas on `Dist`, `NDist`, `Alg`;
* `Defs.lean`   the scheme, as pure functions of the draws and answers, and as an `Alg` tree;
* `Sim.lean`    the tree computes the pure functions: `validate_E`, `validate_cost`,
                `validate_legal`;
* `Cost.lean`   Lemma 6.2: `validate_cost_le`;
* `Light.lean`  Lemma 6.1 (a), (b): `validate_light`;
* `Heavy1.lean` acyclicity (the rank) and the first kind of unmarked cells;
* `Heavy2.lean` the second kind of unmarked cells;
* `Heavy.lean`  Lemma 6.1 (c): `validate_heavy`.
-/

namespace GenSort

/-- **Lemmas 6.1 and 6.2**: the validation scheme satisfies its specification. -/
theorem validate_spec {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd]
    [DecidableEq Nd] : ValidateSpec (validate (n := n) (Grp := Grp) (Nd := Nd)) where
  legal := fun sys h _ hWF => validate_legal sys h hWF
  light := fun sys h _ _ π => validate_light sys h (ord π)
  heavy := fun sys h _ hWF π i => validate_heavy sys hWF h π i
  cost := fun sys h _ _ π => validate_cost_le sys h (ord π)

end GenSort
