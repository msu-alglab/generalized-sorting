import GenSort.Extras.Prop112.Cut

/-!
# Proposition 11.2: blocks of an order, and orders that agree on an initial part

A *block* of an order is a hub or a maximal run of consecutive non-hubs (a *segment* in the
paper).  Position `i` starts a block iff `i = 0`, or the vertex at position `i - 1` is a hub, or
the vertex at position `i` is a hub (`blockStart`).  There are at most `2k + 1` blocks
(`blockIdx_lt`): at most `k` hubs and at most `k + 1` segments.  `blockIdx H π i` is the number
of blocks that start before position `i`.

`Agree π π' i` says that the two orders have the same vertices at the positions below `i`.
-/

namespace GenSort
namespace Prop112

open Finset

variable {n : ℕ} {H : Finset (Fin n)} {k : ℕ} {π π' : Equiv.Perm (Fin n)}

/-- The vertex at position `i` of the order is a hub. -/
def hubAt (H : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ h ∈ H, (π h : ℕ) = i

/-- Position `i` is the first position of a block (a hub, or a maximal run of non-hubs). -/
def blockStart (H : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  i = 0 ∨ hubAt H π (i - 1) ∨ hubAt H π i

open Classical in
/-- The number of blocks that start before position `i`. -/
noncomputable def blockIdx (H : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  ((range i).filter (blockStart H π)).card

/-- A block that starts at `i` is counted by `blockIdx` at every later position. -/
theorem blockIdx_lt_of_lt {i j : ℕ} (hij : i < j) (hb : blockStart H π i) :
    blockIdx H π i < blockIdx H π j := by
  classical
  have hi : i ∉ (range i).filter (blockStart H π) := by simp
  have hsub : insert i ((range i).filter (blockStart H π)) ⊆ (range j).filter (blockStart H π) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hij, hb⟩
    · have := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 this.1; omega),
        this.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi] at this
  exact this

/-- There are at most `2k + 1` blocks. -/
theorem blockIdx_lt {i : ℕ} (hH : H.card = k) (hb : blockStart H π i) :
    blockIdx H π i < 2 * k + 1 := by
  classical
  set S : Finset ℕ :=
    insert 0 ((H.image fun h => (π h : ℕ) + 1) ∪ H.image fun h => (π h : ℕ)) with hS
  have hmem : ∀ j, blockStart H π j → j ∈ S := by
    intro j hj
    rw [hS, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hj with rfl | ⟨h, hh, e⟩ | ⟨h, hh, e⟩
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h, hh, by omega⟩)
    · exact Or.inr (Or.inr ⟨h, hh, e⟩)
  have hi : i ∉ (range i).filter (blockStart H π) := by simp
  have hsub : insert i ((range i).filter (blockStart H π)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hmem _ hb
    · exact hmem _ (Finset.mem_filter.1 hx).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi] at h1
  have h2 : S.card ≤ 2 * k + 1 := by
    calc S.card ≤ ((H.image fun h => (π h : ℕ) + 1) ∪ H.image fun h => (π h : ℕ)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (H.image fun h => (π h : ℕ) + 1).card + (H.image fun h => (π h : ℕ)).card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ k + k + 1 := by
          rw [← hH]
          exact Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
      _ = 2 * k + 1 := by ring
  unfold blockIdx
  omega

/-- The orders `π` and `π'` have the same vertices at all positions below `i`. -/
def Agree (π π' : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∀ v, (π v : ℕ) < i → π' v = π v

theorem Agree.symm {i : ℕ} (h : Agree π π' i) : Agree π' π i := by
  intro v hv
  have hu : π (π.symm (π' v)) = π' v := π.apply_symm_apply _
  have h1 := h (π.symm (π' v)) (by rw [hu]; exact hv)
  rw [hu] at h1
  have h2 : π.symm (π' v) = v := π'.injective h1
  rw [← hu, h2]

theorem hubAt_congr {i j : ℕ} (h : Agree π π' i) (hj : j < i) :
    hubAt H π j ↔ hubAt H π' j := by
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, by rw [h x (by omega)]; exact e⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, by rw [h.symm x (by omega)]; exact e⟩

theorem blockStart_congr {i j : ℕ} (h : Agree π π' i) (hj : j < i) :
    blockStart H π j ↔ blockStart H π' j := by
  unfold blockStart
  rw [hubAt_congr h hj, hubAt_congr h (by omega : j - 1 < i)]

theorem blockIdx_congr {i : ℕ} (h : Agree π π' i) : blockIdx H π i = blockIdx H π' i := by
  classical
  unfold blockIdx
  congr 1
  exact Finset.filter_congr fun j hj => blockStart_congr h (Finset.mem_range.1 hj)

end Prop112
end GenSort
