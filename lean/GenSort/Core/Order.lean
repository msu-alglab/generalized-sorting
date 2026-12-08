import GenSort.Core.Alg

/-!
# Hidden orders and the generalized sorting problem

The vertex set is `Fin n`.  The hidden total order `π` of the paper is represented by its
*position map* `π : Equiv.Perm (Fin n)`: `π v` is the position of the vertex `v`, and
`x ≺ y` means `π x < π y`.
-/

namespace GenSort

variable {n : ℕ}

/-- The answers of the hidden order `π`: `ord π x y = true` iff `x ≺ y`. -/
def ord (π : Equiv.Perm (Fin n)) : Fin n → Fin n → Bool := fun x y => decide (π x < π y)

@[simp] theorem ord_eq_true {π : Equiv.Perm (Fin n)} {x y : Fin n} :
    ord π x y = true ↔ π x < π y := by simp [ord]

/-- The promise of the problem: vertices at consecutive positions of `π` are adjacent in `G`. -/
def IsHamOrder (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, (π x : ℕ) + 1 = (π y : ℕ) → G.Adj x y

open Classical in
/-- `h(G)`: the number of orders in which consecutive vertices are adjacent. -/
noncomputable def numHam (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsHamOrder G π).card

/-- The algorithm outputs the hidden order on every run, for every order allowed by the promise. -/
def Sorts (G : SimpleGraph (Fin n)) (t : Alg (Fin n) (Equiv.Perm (Fin n))) : Prop :=
  ∀ π : Equiv.Perm (Fin n), IsHamOrder G π → ∀ a ∈ t.outs (ord π), a = π

end GenSort
