import GenSort.LowerBound.Kraft

/-!
# Proposition 11.2: the graph `R` and the unused edges of a Hamiltonian order

Setting: `H` is a set of `k` vertices (the hubs) of a graph `G` on `Fin n` such that every vertex
outside `H` has exactly two neighbours outside `H`.  (That the hubs are adjacent to everything is
not needed for the upper bound on `h(G)`.)

* `rest G H`: the graph `R` induced on the non-hubs, as a graph on `Fin n`.
* `card_restEdges`: `R` has exactly `n - k` edges (handshake lemma).
* `Cut G H π u v`: `uv` is an edge of `R` that the order `π` does not use, i.e. `u` and `v` are
  not at consecutive positions; `cutSet G H π` is the set of these edges.
* `card_cutSet_le`: a Hamiltonian order leaves at most `k + 1` edges of `R` unused.  This is the
  paper's "the order leaves exactly as many edges of `R` unused as it has segments", in the form:
  a non-hub is followed in the order by a non-hub (and then the edge between them is a used edge
  of `R`, a different one for each such non-hub), by one of the `k` hubs, or by nothing.
-/

namespace GenSort
namespace Prop112

open Finset

variable {n : ℕ}

/-- The graph `R` induced by `G` on the vertices outside `H`, as a graph on all of `Fin n` (the
vertices of `H` are isolated in it). -/
def rest (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ∉ H ∧ v ∉ H ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.2.2⟩

open Classical in
/-- The edges of `R`. -/
noncomputable def restEdges (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  (rest G H).edgeFinset

variable {G : SimpleGraph (Fin n)} {H : Finset (Fin n)} {k : ℕ}

theorem rest_adj {u v : Fin n} : (rest G H).Adj u v ↔ u ∉ H ∧ v ∉ H ∧ G.Adj u v := Iff.rfl

theorem mem_restEdges {u v : Fin n} : s(u, v) ∈ restEdges G H ↔ (rest G H).Adj u v := by
  classical
  simp [restEdges]

/-- `R` is 2-regular on the non-hubs, so it has `n - k` edges. -/
theorem card_restEdges (hH : H.card = k)
    (two : ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2) :
    (restEdges G H).card = n - k := by
  classical
  have hdeg : ∀ v, (rest G H).degree v = if v ∈ H then 0 else 2 := by
    intro v
    by_cases hv : v ∈ H
    · simp only [hv, ite_true]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext u
      simp [rest_adj, hv]
    · simp only [hv, ite_false]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← two v hv, ← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [rest_adj, hv]
  have hsum := (rest G H).sum_degrees_eq_twice_card_edges
  simp only [hdeg] at hsum
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin,
    hH] at hsum
  unfold restEdges
  omega

/-- `Cut G H π u v`: `uv` is an edge of `R` whose ends are not at consecutive positions of the
order `π`.  These are the edges of `R` that the order does not use. -/
def Cut (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (u v : Fin n) : Prop :=
  (rest G H).Adj u v ∧ (π u : ℕ) + 1 ≠ π v ∧ (π v : ℕ) + 1 ≠ π u

open Classical in
/-- The set of unused edges of `R`. -/
noncomputable def cutSet (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n)) :=
  (restEdges G H).filter fun e => ∀ u v, e = s(u, v) → (π u : ℕ) + 1 ≠ π v

variable {π : Equiv.Perm (Fin n)}

theorem mem_cutSet {u v : Fin n} : s(u, v) ∈ cutSet G H π ↔ Cut G H π u v := by
  classical
  simp only [cutSet, Finset.mem_filter, mem_restEdges, Cut]
  refine and_congr_right fun _ => ⟨fun h => ⟨h u v rfl, h v u Sym2.eq_swap⟩, fun h u' v' e => ?_⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.1
  · exact h.2

theorem cutSet_subset : cutSet G H π ⊆ restEdges G H := by
  classical
  exact Finset.filter_subset _ _

/-- The vertex after `v` in the order (`v` itself if `v` is last). -/
def nx (π : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  if h : (π v : ℕ) + 1 < n then π.symm ⟨π v + 1, h⟩ else v

theorem nx_spec {v : Fin n} (h : (π v : ℕ) + 1 < n) : (π (nx π v) : ℕ) = π v + 1 := by
  simp [nx, h]

theorem nx_eq {v y : Fin n} (h : (π v : ℕ) + 1 = π y) : nx π v = y := by
  apply π.injective
  apply Fin.ext
  rw [nx_spec (by omega), h]

/-- **The order leaves at most `k + 1` edges of `R` unused.** -/
theorem card_cutSet_le (hH : H.card = k)
    (two : ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2) (hπ : IsHamOrder G π) :
    (cutSet G H π).card ≤ k + 1 := by
  classical
  -- the non-hubs followed by a non-hub, and the others
  set A := Hᶜ.filter fun v => ∃ y, y ∉ H ∧ (π v : ℕ) + 1 = π y with hA
  set B := Hᶜ.filter fun v => ¬∃ y, y ∉ H ∧ (π v : ℕ) + 1 = π y with hB
  have hAB : A.card + B.card = n - k := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not, Finset.card_compl, Fintype.card_fin, hH]
  -- a non-hub not followed by a non-hub is followed by a hub or is last
  have hBle : B.card ≤ k + 1 := by
    have hmaps : Set.MapsTo (fun v : Fin n => (π v : ℕ) + 1) (B : Set (Fin n))
        (insert n (H.image fun h => (π h : ℕ)) : Finset ℕ) := by
      intro v hv
      rw [hB, Finset.coe_filter] at hv
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe]
      by_cases hlast : (π v : ℕ) + 1 < n
      · right
        by_contra hno
        apply hv.2
        refine ⟨nx π v, fun hy => hno ⟨nx π v, hy, ?_⟩, ?_⟩
        · rw [nx_spec hlast]
        · rw [nx_spec hlast]
      · left
        have := (π v).2
        omega
    have hinj : Set.InjOn (fun v : Fin n => (π v : ℕ) + 1) (B : Set (Fin n)) := by
      intro v _ v' _ e
      apply π.injective
      apply Fin.ext
      simpa using e
    calc B.card ≤ (insert n (H.image fun h => (π h : ℕ)) : Finset ℕ).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ (H.image fun h => (π h : ℕ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ k + 1 := by rw [← hH]; exact Nat.add_le_add_right Finset.card_image_le 1
  -- a non-hub followed by a non-hub gives a used edge of `R`
  have hAle : A.card ≤ (restEdges G H \ cutSet G H π).card := by
    refine Finset.card_le_card_of_injOn (fun v => s(v, nx π v)) ?_ ?_
    · intro v hv
      rw [hA, Finset.coe_filter] at hv
      obtain ⟨hvH, y, hy, hvy⟩ := hv
      rw [Finset.mem_compl] at hvH
      show s(v, nx π v) ∈ ((restEdges G H \ cutSet G H π : Finset _) : Set _)
      rw [Finset.mem_coe, Finset.mem_sdiff, nx_eq hvy, mem_restEdges, mem_cutSet]
      exact ⟨⟨hvH, hy, hπ v y hvy⟩, fun hc => hc.2.1 hvy⟩
    · intro v hv v' hv' e
      rw [hA, Finset.coe_filter] at hv hv'
      obtain ⟨-, y, -, hvy⟩ := hv
      obtain ⟨-, y', -, hvy'⟩ := hv'
      simp only [nx_eq hvy, nx_eq hvy'] at e
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h1
      · subst h1 h2
        omega
  have hsub := Finset.card_le_card (cutSet_subset (G := G) (H := H) (π := π))
  rw [Finset.card_sdiff_of_subset cutSet_subset, card_restEdges hH two] at hAle
  rw [card_restEdges hH two] at hsub
  omega

end Prop112
end GenSort
