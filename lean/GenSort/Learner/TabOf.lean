import GenSort.Learner.MkTable
import GenSort.Learner.Lemma32Spec

/-!
# The table of an arbitrary set of cells

`tabOf F` is the table with copies of Section 4.2 (`mkTable`) when `F` is a nonempty set of
cells joining distinct vertices, and an empty table otherwise.  It satisfies `TabSpec`.
-/

namespace GenSort

variable {n : ℕ}

/-- The table without cells. -/
def emptyTable (n : ℕ) : Table n where
  F := ∅
  D := 1
  head := id
  star := id
  D_pos := Nat.one_pos
  ne := by simp
  head_fst := by simp
  star_fst := by simp
  head_card := by simp
  star_card := by simp
  heads_card := by simp
  stars_card := by simp

open Classical in
/-- The table with copies of a set of cells (Section 4.2). -/
noncomputable def tabOf (F : Finset (Cell n)) : Table n :=
  if h : F.Nonempty ∧ ∀ cell ∈ F, cell.1 ≠ cell.2 then mkTable F h.2 h.1 else emptyTable n

theorem tabOf_spec : TabSpec (tabOf (n := n)) := by
  intro F hF hne
  have h : F.Nonempty ∧ ∀ cell ∈ F, cell.1 ≠ cell.2 := ⟨hF, hne⟩
  simp only [tabOf, dif_pos h]
  exact ⟨mkTable_F F hne hF, mkTable_D F hne hF⟩

end GenSort
