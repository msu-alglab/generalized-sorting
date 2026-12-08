import GenSort.Learner.Train.BasicSpec
import GenSort.Learner.Train.Miss
import GenSort.Learner.Train.Costs53

/-!
# The training of a class satisfies its specification (Section 5)
-/

namespace GenSort

/-- The training procedure of Section 5 has all the properties used by the learner:
Lemmas 5.1–5.3 and the bounds on flags and pilots of Section 7.1. -/
theorem train_spec {n : ℕ} : TrainSpec (train (n := n)) where
  legal := train_legal
  outs := train_outs_spec
  miss := train_miss
  rankFlip_card := train_rankFlip_card
  marked_cells := train_marked_cells
  cost := train_cost
  flagged_cells := train_flagged_cells
  incomplete := train_incomplete
  pilots_card := train_pilots_card
  pilots_in_stars := train_pilots_in_stars

end GenSort
