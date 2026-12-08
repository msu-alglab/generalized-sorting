import GenSort.Extras.Prop112.Blocks

/-!
# Proposition 11.2: a Hamiltonian order is determined by a short code

A *code* consists of

* `c.1 : Fin (k + 1) → Option (edges of R)`: a list of the unused edges of `R`;
* `c.2.1 : Fin (2k + 1) → H ⊕ Fin (k + 1)`: for the `b`-th block of the order, the hub if the
  block is a hub, and otherwise the index (in the list `c.1`) of an unused edge that contains the
  first vertex of the segment;
* `c.2.2 : Fin (k + 1) → Bool`: for every listed unused edge `{u, v}` with `u < v`, whether `u`
  comes before `v` in the order.

`Rel G H k π c` says that `c` is such a code of `π`.  Every Hamiltonian order has a code
(`exists_code`), and two Hamiltonian orders with a common code are equal (`rel_inj`).  There are
`(n - k + 1)^(k+1) (2k + 1)^(2k+1) 2^(k+1)` codes, hence
`h(G) ≤ n^(k+1) (2k + 1)^(2k+1) 2^(k+1)` (`numHam_le`).

The decoding argument (`step`) determines the vertices of the order one position at a time:

* after a non-hub `w`, the next vertex is the unique neighbour `x` of `w` in `R` such that the
  edge `wx` is used and `x` has not occurred yet, if there is one (`step_nonhub`); this uses only
  the set of unused edges;
* otherwise the position starts a block, and the code names its first vertex: a hub directly, and
  the first vertex of a segment as an end of a listed unused edge `e`.  If one end of `e` has
  occurred already it is the other end, and otherwise it is the end that comes first in the
  order, which the bit of `e` tells (`step_block`).
-/

namespace GenSort
namespace Prop112

open Finset

variable {n : ℕ}

/-- The type of codes. -/
abbrev Code (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (k : ℕ) : Type :=
  (Fin (k + 1) → Option (restEdges G H)) × (Fin (2 * k + 1) → H ⊕ Fin (k + 1)) ×
    (Fin (k + 1) → Bool)

/-- `c` is a code of the order `π`. -/
structure Rel (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (k : ℕ) (π : Equiv.Perm (Fin n))
    (c : Code G H k) : Prop where
  /-- `c.1` lists exactly the unused edges of `R`. -/
  cut : ∀ e : restEdges G H, e.1 ∈ cutSet G H π ↔ ∃ j, c.1 j = some e
  /-- A block that is a hub is described by the hub. -/
  hub : ∀ (v : Fin n) (hv : v ∈ H) (b : Fin (2 * k + 1)), (b : ℕ) = blockIdx H π (π v) →
    c.2.1 b = Sum.inl ⟨v, hv⟩
  /-- A block that is a segment is described by a listed unused edge at its first vertex. -/
  seg : ∀ v : Fin n, v ∉ H → blockStart H π (π v) → ∀ b : Fin (2 * k + 1),
    (b : ℕ) = blockIdx H π (π v) → ∃ j e, c.2.1 b = Sum.inr j ∧ c.1 j = some e ∧ v ∈ e.1
  /-- The bit of a listed edge tells which of its ends comes first in the order. -/
  bit : ∀ (j : Fin (k + 1)) (e : restEdges G H) (u v : Fin n), c.1 j = some e → e.1 = s(u, v) →
    u < v → (c.2.2 j = true ↔ π u < π v)

variable {G : SimpleGraph (Fin n)} {H : Finset (Fin n)} {k : ℕ} {π π' : Equiv.Perm (Fin n)}

/-! ### Every Hamiltonian order has a code -/

/-- A subset with at most `m` elements can be listed by a function on `Fin m`. -/
theorem exists_enum {α : Type} (S T : Finset α) (m : ℕ) (hT : T.card ≤ m) :
    ∃ g : Fin m → Option S, ∀ e : S, e.1 ∈ T ↔ ∃ j, g j = some e := by
  classical
  set l : List S := (S.attach.filter fun e => e.1 ∈ T).toList with hl
  have hlen : l.length ≤ m := by
    rw [hl, Finset.length_toList]
    refine le_trans (Finset.card_le_card_of_injOn (fun e : S => e.1) ?_ ?_) hT
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · intro e _ e' _ h
      exact Subtype.ext h
  refine ⟨fun j => l[(j : ℕ)]?, fun e => ?_⟩
  have hmem : e.1 ∈ T ↔ e ∈ l := by simp [hl]
  rw [hmem, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    have hi' : i < l.length := by
      by_contra hlt
      rw [List.getElem?_eq_none (by omega)] at hi
      exact absurd hi (by simp)
    exact ⟨⟨i, by omega⟩, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj⟩

/-- The first vertex of a segment is an end of an unused edge of `R`: it has two neighbours in
`R`, at most one of them follows it in the order, and none precedes it. -/
theorem exists_cut_at (two : ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2)
    {v : Fin n} (hv : v ∉ H) (hb : blockStart H π (π v)) : ∃ a, Cut G H π v a := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 (two v hv)
  have ha : a ∉ H ∧ G.Adj v a := by
    have : a ∈ {u : Fin n | u ∉ H ∧ G.Adj v u} := by rw [hset]; simp
    exact this
  have hb' : b ∉ H ∧ G.Adj v b := by
    have : b ∈ {u : Fin n | u ∉ H ∧ G.Adj v u} := by rw [hset]; simp
    exact this
  -- no neighbour in `R` is just before `v`
  have hprev : ∀ x, x ∉ H → (π x : ℕ) + 1 ≠ π v := by
    intro x hx e
    rcases hb with h0 | ⟨h, hh, e'⟩ | ⟨h, hh, e'⟩
    · omega
    · have : h = x := π.injective (Fin.ext (by omega))
      exact hx (this ▸ hh)
    · have : h = v := π.injective (Fin.ext e')
      exact hv (this ▸ hh)
  by_cases hnext : (π v : ℕ) + 1 = π a
  · refine ⟨b, ⟨hv, hb'.1, hb'.2⟩, fun e => hab ?_, hprev b hb'.1⟩
    exact π.injective (Fin.ext (by omega))
  · exact ⟨a, ⟨hv, ha.1, ha.2⟩, hnext, hprev a ha.1⟩

theorem exists_code (hH : H.card = k)
    (two : ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2) (hπ : IsHamOrder G π) :
    ∃ c : Code G H k, Rel G H k π c := by
  classical
  obtain ⟨g, hg⟩ := exists_enum (restEdges G H) (cutSet G H π) (k + 1) (card_cutSet_le hH two hπ)
  -- the description of a block by its first vertex
  have hdesc : ∀ v : Fin n, ∃ d : H ⊕ Fin (k + 1), (∀ hv : v ∈ H, d = Sum.inl ⟨v, hv⟩) ∧
      (v ∉ H → blockStart H π (π v) → ∃ j e, d = Sum.inr j ∧ g j = some e ∧ v ∈ e.1) := by
    intro v
    by_cases hv : v ∈ H
    · exact ⟨Sum.inl ⟨v, hv⟩, fun _ => rfl, fun h => absurd hv h⟩
    · by_cases hb : blockStart H π (π v)
      · obtain ⟨a, ha⟩ := exists_cut_at two hv hb
        obtain ⟨j, hj⟩ := (hg ⟨s(v, a), mem_restEdges.2 ha.1⟩).1 (mem_cutSet.2 ha)
        exact ⟨Sum.inr j, fun h => absurd h hv, fun _ _ => ⟨j, _, rfl, hj, by simp⟩⟩
      · exact ⟨Sum.inr 0, fun h => absurd h hv, fun _ h => absurd h hb⟩
  choose desc hdesc1 hdesc2 using hdesc
  -- a block is determined by its index
  have huniq : ∀ v v' : Fin n, blockStart H π (π v) → blockStart H π (π v') →
      blockIdx H π (π v) = blockIdx H π (π v') → v = v' := by
    intro v v' hb hb' e
    apply π.injective
    apply Fin.ext
    rcases Nat.lt_trichotomy (π v : ℕ) (π v') with h | h | h
    · exact absurd e (blockIdx_lt_of_lt h hb).ne
    · exact h
    · exact absurd e (blockIdx_lt_of_lt h hb').ne'
  let f : Fin (2 * k + 1) → H ⊕ Fin (k + 1) := fun b =>
    if h : ∃ v : Fin n, blockStart H π (π v) ∧ blockIdx H π (π v) = b then desc h.choose
    else Sum.inr 0
  have hf : ∀ (v : Fin n) (b : Fin (2 * k + 1)), blockStart H π (π v) →
      (b : ℕ) = blockIdx H π (π v) → f b = desc v := by
    intro v b hb e
    have h : ∃ v : Fin n, blockStart H π (π v) ∧ blockIdx H π (π v) = b := ⟨v, hb, e.symm⟩
    show (if h : ∃ v : Fin n, blockStart H π (π v) ∧ blockIdx H π (π v) = b then desc h.choose
      else Sum.inr 0) = desc v
    split
    · next h' => rw [huniq _ _ h'.choose_spec.1 hb (h'.choose_spec.2.trans e)]
    · next h' => exact absurd h h'
  let bits : Fin (k + 1) → Bool := fun j =>
    decide (∃ (e : restEdges G H) (u v : Fin n), g j = some e ∧ e.1 = s(u, v) ∧ u < v ∧ π u < π v)
  refine ⟨(g, f, bits), hg, ?_, ?_, ?_⟩
  · intro v hv b e
    have hb : blockStart H π (π v) := Or.inr (Or.inr ⟨v, hv, rfl⟩)
    show f b = _
    rw [hf v b hb e]
    exact hdesc1 v hv
  · intro v hv hb b e
    show ∃ j e, f b = Sum.inr j ∧ g j = some e ∧ v ∈ e.1
    rw [hf v b hb e]
    exact hdesc2 v hv hb
  · intro j e u v hj he huv
    change g j = some e at hj
    show bits j = true ↔ π u < π v
    simp only [bits, decide_eq_true_eq]
    constructor
    · rintro ⟨e', u', v', hj', he', huv', hlt⟩
      rw [hj] at hj'
      cases hj'
      rw [he] at he'
      rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlt
      · exact absurd huv (lt_asymm huv')
    · intro hlt
      exact ⟨e, u, v, hj, he, huv, hlt⟩

/-! ### Two Hamiltonian orders with a common code are equal -/

/-- Orders with a common code have the same unused edges. -/
theorem Rel.cut_iff {c : Code G H k} (hc : Rel G H k π c) (hc' : Rel G H k π' c) (u v : Fin n) :
    Cut G H π u v ↔ Cut G H π' u v := by
  by_cases hR : (rest G H).Adj u v
  · have h1 := hc.cut ⟨s(u, v), mem_restEdges.2 hR⟩
    have h2 := hc'.cut ⟨s(u, v), mem_restEdges.2 hR⟩
    rw [mem_cutSet] at h1 h2
    exact h1.trans h2.symm
  · exact ⟨fun h => absurd h.1 hR, fun h => absurd h.1 hR⟩

/-- **Decoding inside a segment.**  If the orders agree below position `i`, the vertex `w` at
position `i - 1` is a non-hub and the vertex `x` at position `i` of `π` is a non-hub, then `x`
is at position `i` of `π'` as well: the edge `wx` of `R` is used by `π`, hence by `π'`, so `x`
is next to `w` in `π'`, and it is not before `w` because the orders agree there. -/
theorem step_nonhub {i : ℕ} (hπ : IsHamOrder G π)
    (hcut : ∀ u v, Cut G H π' u v → Cut G H π u v) (hA : Agree π π' i) {w x : Fin n}
    (hw : w ∉ H) (hx : x ∉ H) (hwi : (π w : ℕ) + 1 = i) (hxi : (π x : ℕ) = i) :
    (π' x : ℕ) = i := by
  have hR : (rest G H).Adj w x := ⟨hw, hx, hπ w x (by omega)⟩
  have hncut : ¬Cut G H π' w x := fun h => (hcut w x h).2.1 (by omega)
  have hw' : (π' w : ℕ) = π w := by rw [hA w (by omega)]
  by_contra hne
  have h1 : (π' w : ℕ) + 1 ≠ π' x := by omega
  have h2 : (π' x : ℕ) + 1 = π' w := by
    by_contra h2
    exact hncut ⟨hR, h1, h2⟩
  have h3 : (π x : ℕ) = π' x := by rw [hA.symm x (by omega)]
  omega

/-- **Decoding at the start of a block.**  If the orders agree below position `i` and position
`i` starts a block in both, then the code determines the vertex at position `i`. -/
theorem step_block {c : Code G H k} {i : ℕ} (hH : H.card = k) (hc : Rel G H k π c)
    (hc' : Rel G H k π' c) (hA : Agree π π' i) (hb : blockStart H π i)
    (hb' : blockStart H π' i) {x x' : Fin n} (hx : (π x : ℕ) = i) (hx' : (π' x' : ℕ) = i) :
    x = x' := by
  have hbi : blockIdx H π (π x) = blockIdx H π i := by rw [hx]
  have hbi' : blockIdx H π' (π' x') = blockIdx H π i := by rw [hx', blockIdx_congr hA]
  set b : Fin (2 * k + 1) := ⟨blockIdx H π i, blockIdx_lt hH hb⟩ with hbdef
  have hbv : (b : ℕ) = blockIdx H π i := rfl
  by_cases hxH : x ∈ H
  · have h1 := hc.hub x hxH b (hbv.trans hbi.symm)
    by_cases hx'H : x' ∈ H
    · have h2 := hc'.hub x' hx'H b (hbv.trans hbi'.symm)
      rw [h1] at h2
      exact congrArg Subtype.val (Sum.inl.inj h2)
    · obtain ⟨j, e, h2, -⟩ := hc'.seg x' hx'H (by rw [hx']; exact hb') b (hbv.trans hbi'.symm)
      rw [h1] at h2
      cases h2
  · obtain ⟨j, e, h1, hg, hxe⟩ := hc.seg x hxH (by rw [hx]; exact hb) b (hbv.trans hbi.symm)
    by_cases hx'H : x' ∈ H
    · have h2 := hc'.hub x' hx'H b (hbv.trans hbi'.symm)
      rw [h1] at h2
      cases h2
    · obtain ⟨j', e', h2, hg', hx'e⟩ :=
        hc'.seg x' hx'H (by rw [hx']; exact hb') b (hbv.trans hbi'.symm)
      rw [h1] at h2
      obtain rfl : j = j' := Sum.inr.inj h2
      rw [hg] at hg'
      obtain rfl : e = e' := Option.some.inj hg'
      by_contra hne
      have he : e.1 = s(x, x') := (Sym2.mem_and_mem_iff hne).1 ⟨hxe, hx'e⟩
      -- in `π`, `x` is at position `i` and `x'` comes later
      have hlt : π x < π x' := by
        rw [Fin.lt_def]
        have hne1 : (π x' : ℕ) ≠ i := fun h => hne (π.injective (Fin.ext (hx.trans h.symm)))
        have hnl : ¬(π x' : ℕ) < i := fun h => by
          have := hA x' h
          rw [this] at hx'
          omega
        omega
      -- in `π'`, `x'` is at position `i` and `x` comes later
      have hlt' : π' x' < π' x := by
        rw [Fin.lt_def]
        have hne1 : (π' x : ℕ) ≠ i := fun h => hne (π'.injective (Fin.ext (h.trans hx'.symm)))
        have hnl : ¬(π' x : ℕ) < i := fun h => by
          have := hA.symm x h
          rw [this] at hx
          omega
        omega
      rcases lt_or_gt_of_ne hne with hxx | hxx
      · have b1 := hc.bit j e x x' hg he hxx
        have b2 := hc'.bit j e x x' hg he hxx
        exact lt_asymm hlt' (b2.1 (b1.2 hlt))
      · have he' : e.1 = s(x', x) := he.trans Sym2.eq_swap
        have b1 := hc.bit j e x' x hg he' hxx
        have b2 := hc'.bit j e x' x hg he' hxx
        exact lt_asymm hlt (b1.1 (b2.2 hlt'))

/-- **One step of the decoding.**  If two Hamiltonian orders with a common code agree below
position `i`, they agree at position `i`. -/
theorem step {c : Code G H k} {i : ℕ} (hH : H.card = k) (hπ : IsHamOrder G π)
    (hπ' : IsHamOrder G π') (hc : Rel G H k π c) (hc' : Rel G H k π' c) (hi : i < n)
    (hA : Agree π π' i) (x : Fin n) (hx : (π x : ℕ) = i) : (π' x : ℕ) = i := by
  -- the vertex at position `i` of `π'`
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n, (π' x' : ℕ) = i := ⟨π'.symm ⟨i, hi⟩, by simp⟩
  have hblock : blockStart H π i → blockStart H π' i → (π' x : ℕ) = i := by
    intro hb hb'
    rw [step_block hH hc hc' hA hb hb' hx hx']
    exact hx'
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact hblock (Or.inl h0) (Or.inl h0)
  -- the vertex at position `i - 1` of both orders
  obtain ⟨w, hw⟩ : ∃ w : Fin n, (π w : ℕ) = i - 1 := ⟨π.symm ⟨i - 1, by omega⟩, by simp⟩
  have hw' : (π' w : ℕ) = i - 1 := by rw [hA w (by omega)]; exact hw
  by_cases hwH : w ∈ H
  · exact hblock (Or.inr (Or.inl ⟨w, hwH, hw⟩)) (Or.inr (Or.inl ⟨w, hwH, hw'⟩))
  by_cases hxH : x ∈ H
  · by_cases hx'H : x' ∈ H
    · exact hblock (Or.inr (Or.inr ⟨x, hxH, hx⟩)) (Or.inr (Or.inr ⟨x', hx'H, hx'⟩))
    · have h := step_nonhub hπ' (fun u v => (hc.cut_iff hc' u v).1) hA.symm hwH hx'H
        (by omega) hx'
      have : x' = x := π.injective (Fin.ext (h.trans hx.symm))
      rw [← this]
      exact hx'
  · exact step_nonhub hπ (fun u v => (hc.cut_iff hc' u v).2) hA hwH hxH (by omega) hx

/-- Two Hamiltonian orders with a common code are equal. -/
theorem rel_inj {c : Code G H k} (hH : H.card = k) (hπ : IsHamOrder G π)
    (hπ' : IsHamOrder G π') (hc : Rel G H k π c) (hc' : Rel G H k π' c) : π = π' := by
  have hall : ∀ i, i ≤ n → Agree π π' i := by
    intro i
    induction i with
    | zero => intro _ v hv; omega
    | succ i ih =>
      intro hi v hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · exact ih (by omega) v h
      · exact Fin.ext ((step hH hπ hπ' hc hc' (by omega) (ih (by omega)) v h).trans h.symm)
  exact Equiv.ext fun v => (hall n le_rfl v (π v).2).symm

/-! ### The count -/

/-- **Proposition 11.2, the count.**  If `H` is a set of `k ≥ 1` vertices such that every vertex
outside `H` has exactly two neighbours outside `H`, then
`h(G) ≤ n^(k+1) (2k+1)^(2k+1) 2^(k+1)`. -/
theorem numHam_le (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (hk : 1 ≤ k) (hH : H.card = k)
    (two : ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2) :
    numHam G ≤ n ^ (k + 1) * (2 * k + 1) ^ (2 * k + 1) * 2 ^ (k + 1) := by
  classical
  have hex : ∀ π : {π : Equiv.Perm (Fin n) // IsHamOrder G π}, ∃ c : Code G H k,
      Rel G H k π.1 c := fun π => exists_code hH two π.2
  choose enc henc using hex
  have hinj : Function.Injective enc := by
    intro π π' e
    have h' := henc π'
    rw [← e] at h'
    exact Subtype.ext (rel_inj hH π.2 π'.2 (henc π) h')
  have hcard := Fintype.card_le_of_injective enc hinj
  have hkn : k ≤ n := by
    rw [← hH]
    simpa using Finset.card_le_univ H
  have hC : Fintype.card (Code G H k) =
      (n - k + 1) ^ (k + 1) * (2 * k + 1) ^ (2 * k + 1) * 2 ^ (k + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_coe,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, card_restEdges hH two, hH]
    rw [show k + (k + 1) = 2 * k + 1 by ring, mul_assoc]
  rw [numHam_eq_card G, ← Fintype.card_subtype]
  refine hcard.trans ?_
  rw [hC]
  have hle : n - k + 1 ≤ n := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _))

end Prop112
end GenSort
