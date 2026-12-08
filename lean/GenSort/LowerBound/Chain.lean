import GenSort.LowerBound.Complete

/-!
# The chain of cliques (construction in the proof of Theorem 1.2)

`chainGraph n b`: the vertices `0, …, n - 1` are split into blocks of `b` consecutive vertices
(the block of `x` is `x / b`; the last block may be shorter), every block is a clique and every
two consecutive blocks are completely joined.

* `chainGraph_card_edgeFinset_le`: at most `(3/2) n b` edges.  (The paper counts
  `n (b - 1) / 2 + n b`; here every vertex has at most `3 b` neighbours, which gives the same
  bound `(3/2) n b` through the degree sum.)
* `pow_factorial_le_numHam_chainGraph`: `h ≥ (b!)^⌊n/b⌋`, since every position map that keeps
  every vertex in its block is a Hamiltonian order.  The count of these maps is Mathlib's
  `DomMulAct.stabilizer_card'`.
* `exists_le_edgeSet_ncard_eq`: edges can be added to reach any prescribed number of edges up to
  `C(n, 2)`, and `numHam_mono`: adding edges does not decrease `h`.
-/

namespace GenSort

open Nat

/-- The chain of cliques with blocks of `b` consecutive vertices: two distinct vertices are
adjacent iff their block indices differ by at most one. -/
def chainGraph (n b : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x : ℕ) / b ≤ (y : ℕ) / b + 1 ∧ (y : ℕ) / b ≤ (x : ℕ) / b + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem chainGraph_adj {n b : ℕ} {x y : Fin n} :
    (chainGraph n b).Adj x y ↔
      x ≠ y ∧ (x : ℕ) / b ≤ (y : ℕ) / b + 1 ∧ (y : ℕ) / b ≤ (x : ℕ) / b + 1 :=
  Iff.rfl

instance (n b : ℕ) : DecidableRel (chainGraph n b).Adj := fun _ _ =>
  decidable_of_iff _ chainGraph_adj.symm

/-! ### The number of edges -/

/-- Every vertex has at most `3 b` neighbours: they lie in three consecutive blocks. -/
theorem chainGraph_degree_le (n b : ℕ) (hb : 0 < b) (v : Fin n) :
    (chainGraph n b).degree v ≤ 3 * b := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((chainGraph n b).neighborFinset v).card
      ≤ (Finset.Ico (((v : ℕ) / b - 1) * b) (((v : ℕ) / b + 2) * b)).card := by
        refine Finset.card_le_card_of_injOn (fun y : Fin n => (y : ℕ)) ?_
          (fun _ _ _ _ h => Fin.ext h)
        intro y hy
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, chainGraph_adj] at hy
        rw [Finset.mem_coe, Finset.mem_Ico]
        show ((v : ℕ) / b - 1) * b ≤ (y : ℕ) ∧ (y : ℕ) < ((v : ℕ) / b + 2) * b
        constructor
        · rw [← Nat.le_div_iff_mul_le hb]; exact Nat.sub_le_of_le_add hy.2.1
        · rw [← Nat.div_lt_iff_lt_mul hb]; omega
    _ = ((v : ℕ) / b + 2) * b - ((v : ℕ) / b - 1) * b := Nat.card_Ico _ _
    _ = ((v : ℕ) / b + 2 - ((v : ℕ) / b - 1)) * b := (Nat.sub_mul _ _ _).symm
    _ ≤ 3 * b := Nat.mul_le_mul_right b (by omega)

/-- The chain of cliques has at most `(3/2) n b` edges. -/
theorem chainGraph_card_edgeFinset_le (n b m : ℕ) (hb : 0 < b) (h : 3 * n * b ≤ 2 * m) :
    (chainGraph n b).edgeFinset.card ≤ m := by
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (chainGraph n b)
  have h2 : ∑ v, (chainGraph n b).degree v ≤ ∑ _v : Fin n, 3 * b :=
    Finset.sum_le_sum fun v _ => chainGraph_degree_le n b hb v
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h1] at h2
  have h3 : n * (3 * b) = 3 * n * b := by ring
  omega

/-! ### The number of Hamiltonian orders -/

/-- A position map that keeps every vertex in its block is a Hamiltonian order. -/
theorem isHamOrder_chainGraph_of_blocks {n b : ℕ} (π : Equiv.Perm (Fin n))
    (h : ∀ x, ((π x : Fin n) : ℕ) / b = (x : ℕ) / b) : IsHamOrder (chainGraph n b) π := by
  intro x y hxy
  rw [chainGraph_adj]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; omega
  · rw [← h x, ← h y, ← hxy]
    exact (Nat.div_le_div_right (Nat.le_succ _)).trans (Nat.le_succ _)
  · rw [← h x, ← h y, ← hxy, Nat.succ_div]
    split_ifs <;> omega

/-- A full block has `b` vertices. -/
theorem card_block (n b i : ℕ) (hb : 0 < b) (hi : (i + 1) * b ≤ n)
    [Fintype {a : Fin n // (a : ℕ) / b = i}] :
    Fintype.card {a : Fin n // (a : ℕ) / b = i} = b := by
  have e : (i + 1) * b = i * b + b := by ring
  rw [e] at hi
  rw [Fintype.card_subtype]
  have hmap : (Finset.univ.filter fun a : Fin n => (a : ℕ) / b = i).map Fin.valEmbedding =
      Finset.Ico (i * b) (i * b + b) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Nat.div_eq_iff hb] at ha
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      rw [Nat.div_eq_iff hb]
      constructor
      · exact h1
      · show x ≤ i * b + b - 1
        omega
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- `h(G) ≥ (b!)^⌊n/b⌋` for the chain of cliques. -/
theorem pow_factorial_le_numHam_chainGraph (n b : ℕ) (hb : 0 < b) :
    (b !) ^ (n / b) ≤ numHam (chainGraph n b) := by
  classical
  let f : Fin n → ℕ := fun x => (x : ℕ) / b
  have hfull : ∀ i ∈ Finset.range (n / b), Fintype.card {a : Fin n // f a = i} = b := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact card_block n b i hb
      ((Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)).trans (Nat.div_mul_le_self n b))
  have h1 : (b !) ^ (n / b) ≤
      ∏ i ∈ Finset.univ.image f, (Fintype.card {a : Fin n // f a = i})! := by
    calc (b !) ^ (n / b)
        = ∏ i ∈ Finset.range (n / b), (Fintype.card {a : Fin n // f a = i})! := by
          rw [Finset.prod_congr rfl fun i hi => by rw [hfull i hi], Finset.prod_const,
            Finset.card_range]
      _ ≤ ∏ i ∈ Finset.univ.image f, (Fintype.card {a : Fin n // f a = i})! := by
          refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun i _ _ => Nat.factorial_pos _
          intro i hi
          have hcard := hfull i hi
          have hne : Nonempty {a : Fin n // f a = i} :=
            Fintype.card_pos_iff.1 (by rw [hcard]; exact hb)
          obtain ⟨a, ha⟩ := hne
          exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
  have h2 : Fintype.card {g : Equiv.Perm (Fin n) // f ∘ g = f} ≤ numHam (chainGraph n b) := by
    rw [numHam_eq_card, Fintype.card_subtype]
    refine Finset.card_le_card fun π hπ => ?_
    rw [Finset.mem_filter] at hπ ⊢
    exact ⟨hπ.1, isHamOrder_chainGraph_of_blocks π fun x => congrFun hπ.2 x⟩
  exact (h1.trans_eq (DomMulAct.stabilizer_card' f).symm).trans h2

/-! ### Adding edges -/

/-- Adding edges does not decrease the number of Hamiltonian orders. -/
theorem numHam_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G ≤ H) : numHam G ≤ numHam H := by
  classical
  rw [numHam_eq_card, numHam_eq_card]
  refine Finset.card_le_card fun π hπ => ?_
  rw [Finset.mem_filter] at hπ ⊢
  exact ⟨hπ.1, hπ.2.mono hGH⟩

/-- Edges can be added to a graph to reach exactly `m` edges, for every `m` between its number
of edges and `C(n, 2)`. -/
theorem exists_le_edgeSet_ncard_eq {n : ℕ} (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (m : ℕ) (h₀ : G₀.edgeFinset.card ≤ m) (hm : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G₀ ≤ G ∧ G.edgeSet.ncard = m := by
  classical
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  obtain ⟨u, hsu, hut, hu⟩ := Finset.exists_subsuperset_card_eq
    (SimpleGraph.edgeFinset_subset_edgeFinset.2 (le_top : G₀ ≤ ⊤)) h₀ (htop ▸ hm)
  have hedge : (SimpleGraph.fromEdgeSet (u : Set (Sym2 (Fin n)))).edgeSet = u := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, ?_⟩
      have hetop := hut he
      rw [SimpleGraph.mem_edgeFinset] at hetop
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ hetop
  refine ⟨SimpleGraph.fromEdgeSet u, ?_, ?_⟩
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, hedge, ← SimpleGraph.coe_edgeFinset]
    exact Finset.coe_subset.2 hsu
  · rw [hedge, Set.ncard_coe_finset, hu]

end GenSort
