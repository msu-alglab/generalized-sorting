import GenSort.LowerBound.Kraft

/-!
# Proposition 11.2, part (i): the hubs

A graph on `Fin n` whose degree multiset consists of `k` copies of `n - 1` and `n - k` copies of
`k + 2` has a set `H` of `k` vertices adjacent to all others such that every vertex outside `H`
has exactly two neighbours outside `H`.

If `k + 2 ≠ n - 1`, the set `H` is the set of vertices of degree `n - 1`.  If `k + 2 = n - 1`
all degrees are `n - 1`, the graph is complete, and any `k` vertices will do; the proof treats the
two cases together by choosing `H` as a `k`-subset of the vertices of degree `n - 1`.
-/

namespace GenSort
namespace Prop112

open Finset

variable {n : ℕ}

/-- Every degree is one of the two values of the degree sequence. -/
theorem degree_mem {k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : (Finset.univ.val.map fun v => G.degree v) =
        Multiset.replicate k (n - 1) + Multiset.replicate (n - k) (k + 2)) (v : Fin n) :
    G.degree v = n - 1 ∨ G.degree v = k + 2 := by
  have h : G.degree v ∈ (Finset.univ.val.map fun v => G.degree v) :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ_val v)
  rw [hdeg, Multiset.mem_add] at h
  rcases h with h | h
  · exact Or.inl (Multiset.eq_of_mem_replicate h)
  · exact Or.inr (Multiset.eq_of_mem_replicate h)

/-- The number of vertices of degree `n - 1`. -/
theorem card_degree_eq {k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : (Finset.univ.val.map fun v => G.degree v) =
        Multiset.replicate k (n - 1) + Multiset.replicate (n - k) (k + 2)) :
    (univ.filter fun v => G.degree v = n - 1).card =
      k + if k + 2 = n - 1 then n - k else 0 := by
  have h := congrArg (Multiset.count (n - 1)) hdeg
  rw [Multiset.count_map, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate] at h
  simp only [ite_true] at h
  rw [← h]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun x _ => eq_comm

/-- **Proposition 11.2, the structure.** -/
theorem exists_hubs (n k : ℕ) (_hk : 1 ≤ k) (_hn : k + 3 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hdeg : (Finset.univ.val.map fun v => G.degree v) =
        Multiset.replicate k (n - 1) + Multiset.replicate (n - k) (k + 2)) :
    ∃ H : Finset (Fin n), H.card = k ∧ (∀ v ∈ H, ∀ u, u ≠ v → G.Adj v u) ∧
      ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2 := by
  classical
  have hcount := card_degree_eq G hdeg
  obtain ⟨H, hHsub, hHcard⟩ :=
    Finset.exists_subset_card_eq (s := univ.filter fun v => G.degree v = n - 1) (n := k)
      (by rw [hcount]; exact Nat.le_add_right _ _)
  have hadj : ∀ v ∈ H, ∀ u, u ≠ v → G.Adj v u := by
    intro v hv u huv
    have hd : G.degree v = Fintype.card (Fin n) - 1 := by
      simpa using (Finset.mem_filter.1 (hHsub hv)).2
    exact (G.degree_eq_card_sub_one v).1 hd (Ne.symm huv)
  refine ⟨H, hHcard, hadj, ?_⟩
  intro v hv
  -- the degree of a vertex outside `H` is `k + 2`
  have hdv : G.degree v = k + 2 := by
    rcases degree_mem G hdeg v with h | h
    · by_cases hc : k + 2 = n - 1
      · omega
      · simp only [hc, ite_false, add_zero] at hcount
        have hH : H = univ.filter fun v => G.degree v = n - 1 :=
          Finset.eq_of_subset_of_card_le hHsub (by rw [hcount, hHcard])
        exact absurd (hH ▸ Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩) hv
    · exact h
  have hsub : H ⊆ G.neighborFinset v := by
    intro h hh
    rw [SimpleGraph.mem_neighborFinset]
    exact (hadj h hh v (fun e => hv (e ▸ hh))).symm
  have hset : {u : Fin n | u ∉ H ∧ G.Adj v u} = ↑(G.neighborFinset v \ H) := by
    ext u
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub,
    SimpleGraph.card_neighborFinset_eq_degree, hdv, hHcard]
  omega

end Prop112
end GenSort
