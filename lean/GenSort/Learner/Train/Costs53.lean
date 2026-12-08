import GenSort.Learner.Train.Costs53Rank
import GenSort.Learner.Train.Costs53Mark

/-!
# Lemma 5.3: the rank correction and the marks

The two expectation bounds of Lemma 5.3 for the training `train` of `Defs.lean`:

* `train_rankFlip_card` (`Costs53Rank.lean`): the rank correction flips at most `f/36` cells in
  expectation;
* `train_marked_cells` (`Costs53Mark.lean`): the marked left copies have at most `f/36` cells in
  expectation.

They are the fields `rankFlip_card` and `marked_cells` of `TrainSpec`; the `example` below checks
that the statements are accepted there.
-/

namespace GenSort

/-- The two theorems have exactly the types of the fields `rankFlip_card` and `marked_cells` of
`TrainSpec` for `train`. -/
example {n : ℕ} (h : TrainSpec (train (n := n))) : TrainSpec (train (n := n)) :=
  { h with rankFlip_card := train_rankFlip_card, marked_cells := train_marked_cells }

end GenSort
