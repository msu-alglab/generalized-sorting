import GenSort.LowerBound.Main

/-!
# Sanity checks of the model

Small facts that test the definitions of `GenSort/Core` and show that the statements of
`GenSort/Statements.lean` are not vacuous: on two adjacent vertices, one comparison sorts, and
no algorithm sorts with fewer than one comparison in expectation.
-/

namespace GenSort

open Nat in
/-- The complete graph on two vertices has exactly two Hamiltonian orders. -/
example : numHam (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [numHam_top]; rfl

/-- Sorting two adjacent vertices: compare them and output the order. -/
def sort2 : Alg (Fin 2) (Equiv.Perm (Fin 2)) :=
  Alg.query 0 1 fun b => Alg.ret (if b then 1 else Equiv.swap 0 1)

theorem sort2_legal : sort2.Legal (⊤ : SimpleGraph (Fin 2)).Adj := by
  refine ⟨?_, fun _ => trivial⟩
  simp

theorem sort2_cost (π : Equiv.Perm (Fin 2)) : sort2.cost (ord π) = 1 := by
  simp [sort2]

/-- `sort2` outputs the hidden order on every run. -/
theorem sort2_sorts : Sorts (⊤ : SimpleGraph (Fin 2)) sort2 := by
  intro π _ a ha
  simp only [sort2, Alg.outs_query, Alg.outs_ret, Set.mem_singleton_iff] at ha
  subst ha
  by_cases h : π 0 < π 1
  · have h0 : π 0 = 0 := by omega
    have h1 : π 1 = 1 := by omega
    simp only [ord, h, decide_true, if_true]
    ext x; fin_cases x <;> simp [h0, h1]
  · have hne : π 0 ≠ π 1 := fun hc => by simpa using π.injective hc
    have h0 : π 0 = 1 := by omega
    have h1 : π 1 = 0 := by omega
    simp only [ord, h, decide_false]
    ext x; fin_cases x <;> simp [h0, h1]

/-- One comparison is necessary: every algorithm that sorts two adjacent vertices makes at least
one comparison in expectation on some order (Lemma 10.1 with `h(G) = 2`). -/
theorem one_le_cost_of_sorts2 (t : Alg (Fin 2) (Equiv.Perm (Fin 2)))
    (ht : Sorts (⊤ : SimpleGraph (Fin 2)) t) : ∃ π : Equiv.Perm (Fin 2), 1 ≤ t.cost (ord π) := by
  have h2 : numHam (⊤ : SimpleGraph (Fin 2)) = 2 := by rw [numHam_top]; rfl
  obtain ⟨π, _, hπ⟩ := lemma_10_1 2 ⊤ t ht (by rw [h2]; norm_num)
  refine ⟨π, ?_⟩
  rw [h2] at hπ
  simpa using hπ

end GenSort
