import GenSort.Core.Sample
import GenSort.Core.Order
import GenSort.Learner.Consts

/-!
# Residual tables, copies, and the output of training (Sections 4.2 and 5): shared definitions

A *cell* is an edge oriented by the fitted order `P`, stored as the pair
`(left endpoint, right endpoint)`.  It is *positive* if the right endpoint truly precedes the
left one, that is, if `P` is wrong on it; one comparison reveals this.

A `Table` is a residual table of one class together with its split into left copies and stars
(right copies), abstractly: all that later sections use are the properties listed as fields.
-/

namespace GenSort

variable {n : ℕ}

/-- A cell: `(left endpoint, right endpoint)`. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- A copy of a vertex (a left copy or a star): `(vertex, index of the copy)`. -/
abbrev Copy (n : ℕ) := Fin n × Fin n

/-- A cell `(x, y)` is positive if `y ≺ x`: the comparison of `(y, x)` answers `true`. -/
def cellPos (o : Fin n → Fin n → Bool) (c : Cell n) : Bool := o c.2 c.1

/-- A residual table with its copies. -/
structure Table (n : ℕ) where
  /-- The cells. -/
  F : Finset (Cell n)
  /-- The copy capacity `D`. -/
  D : ℕ
  /-- The left copy (head) of a cell. -/
  head : Cell n → Copy n
  /-- The right copy (star) of a cell. -/
  star : Cell n → Copy n
  D_pos : 0 < D
  /-- Cells join distinct vertices. -/
  ne : ∀ c ∈ F, c.1 ≠ c.2
  /-- The head of a cell is a copy of its left endpoint. -/
  head_fst : ∀ c ∈ F, (head c).1 = c.1
  /-- The star of a cell is a copy of its right endpoint. -/
  star_fst : ∀ c ∈ F, (star c).1 = c.2
  /-- Every left copy has at most `D` cells. -/
  head_card : ∀ x : Copy n, (F.filter fun c => head c = x).card ≤ D
  /-- Every star has at most `D` cells. -/
  star_card : ∀ v : Copy n, (F.filter fun c => star c = v).card ≤ D
  /-- There are at most `2n` left copies. -/
  heads_card : (F.image head).card ≤ 2 * n
  /-- There are at most `2n` stars. -/
  stars_card : (F.image star).card ≤ 2 * n

namespace Table

variable (T : Table n)

/-- The positive cells `B` of the table. -/
def B (o : Fin n → Fin n → Bool) : Finset (Cell n) := T.F.filter fun c => cellPos o c = true

/-- `N_v`: the heads of the cells of the star `v`. -/
def N (v : Copy n) : Finset (Copy n) := (T.F.filter fun c => T.star c = v).image T.head

/-- A star is flagged if one of its heads that is a pilot has a positive cell at it. -/
def flagged (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) (v : Copy n) : Prop :=
  ∃ c ∈ T.F, T.star c = v ∧ pilots (T.head c) = true ∧ cellPos o c = true

/-- A left copy is marked if its cell at a retained star is positive. -/
def marked (o : Fin n → Fin n → Bool) (ret : List (Copy n)) (x : Copy n) : Prop :=
  ∃ c ∈ T.F, T.head c = x ∧ T.star c ∈ ret ∧ cellPos o c = true

end Table

/-- What the training of one class returns. -/
structure TrainOut (n : ℕ) where
  /-- Whether the training batch had at least `N` records. -/
  complete : Bool
  /-- The stars of the retained records, in scan order (empty for an incomplete class). -/
  ret : List (Copy n)
  /-- The pilots among the left copies. -/
  pilots : Copy n → Bool
  /-- The cells flipped by the rank correction (empty for an incomplete class). -/
  rankFlip : Finset (Cell n)

open Classical in
/-- The ideal correction `C*`: the cells at flagged stars, the cells of marked left copies, and
the cells flipped by the rank correction. -/
noncomputable def Table.cstar (T : Table n) (o : Fin n → Fin n → Bool) (out : TrainOut n) :
    Finset (Cell n) :=
  T.F.filter fun c =>
    T.flagged o out.pilots (T.star c) ∨ T.marked o out.ret (T.head c) ∨ c ∈ out.rankFlip

end GenSort
