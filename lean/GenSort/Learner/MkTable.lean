import GenSort.Learner.Table

/-!
# Left copies and stars of a residual table (Section 4.2, "Copies")

Given the cells `F` of a class, put `D = ⌈f/n⌉` with `f = |F|`.  For each vertex `x`, the cells
of `F` with left endpoint `x` are ordered by their right endpoint and cut into consecutive groups
of `D` cells: the cell of rank `r` (the number of cells `(x, y')` of `F` with `y' < y`) goes to
the left copy `(x, ⌊r/D⌋)`.  Stars are defined in the same way with the two endpoints exchanged.

Both sides are instances of one construction `MkTable.copyOf`, which is parametrized by the two
coordinate maps `a` (the vertex of the copy) and `b` (the coordinate used for the order).

Main definitions and results:

* `mkTable F hne hF : Table n`
* `mkTable_F`, `mkTable_D`, `mkTable_D_bounds`
-/

namespace GenSort

variable {n : ℕ}

namespace MkTable

/-- The rank of the cell `c` among the cells of `F` with the same `a`-coordinate, ordered by
their `b`-coordinate: the number of cells `c'` of `F` with `a c' = a c` and `b c' < b c`. -/
def rank (F : Finset (Cell n)) (a b : Cell n → Fin n) (c : Cell n) : ℕ :=
  (F.filter fun c' => a c' = a c ∧ b c' < b c).card

/-- The rank of `c` is at most `b c`, since the cells counted have distinct `b`-coordinates
below `b c`. -/
theorem rank_le (F : Finset (Cell n)) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (c : Cell n) :
    rank F a b c ≤ (b c).val := by
  have h := Finset.card_le_card_of_injOn
    (s := F.filter fun c' => a c' = a c ∧ b c' < b c) (t := Finset.Iio (b c)) b ?_ ?_
  · simpa [rank] using h
  · intro c' hc'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc'
    simpa using hc'.2.2
  · intro c1 h1 c2 h2 h12
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
    exact hinj c1 c2 (h1.2.1.trans h2.2.1.symm) h12

theorem rank_lt (F : Finset (Cell n)) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (c : Cell n) :
    rank F a b c < n :=
  lt_of_le_of_lt (rank_le F a b hinj c) (b c).isLt

/-- The rank is strictly increasing in the `b`-coordinate. -/
theorem rank_lt_rank (F : Finset (Cell n)) (a b : Cell n → Fin n) {c c' : Cell n}
    (hc : c ∈ F) (ha : a c = a c') (hb : b c < b c') :
    rank F a b c < rank F a b c' := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c, by simp [hc, ha, hb], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1.trans ha, hx.2.2.trans hb⟩

/-- The rank is injective on the cells of `F` with a given `a`-coordinate. -/
theorem rank_inj (F : Finset (Cell n)) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') {c c' : Cell n}
    (hc : c ∈ F) (hc' : c' ∈ F) (ha : a c = a c') (hr : rank F a b c = rank F a b c') :
    c = c' := by
  apply hinj c c' ha
  rcases lt_trichotomy (b c) (b c') with h | h | h
  · exact absurd hr (rank_lt_rank F a b hc ha h).ne
  · exact h
  · exact absurd hr (rank_lt_rank F a b hc' ha.symm h).ne'

/-- The rank of a cell of `F` is less than the number of cells with the same `a`-coordinate. -/
theorem rank_lt_deg (F : Finset (Cell n)) (a b : Cell n → Fin n) {c : Cell n} (hc : c ∈ F) :
    rank F a b c < (F.filter fun c' => a c' = a c).card := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c, by simp [hc], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩

/-- The copy of the cell `c`: the vertex is `a c` and the index is `⌊rank c / D⌋`. -/
def copyOf (F : Finset (Cell n)) (D : ℕ) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (c : Cell n) : Copy n :=
  (a c, ⟨rank F a b c / D, lt_of_le_of_lt (Nat.div_le_self _ _) (rank_lt F a b hinj c)⟩)

@[simp] theorem copyOf_fst (F : Finset (Cell n)) (D : ℕ) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (c : Cell n) :
    (copyOf F D a b hinj c).1 = a c := rfl

@[simp] theorem copyOf_snd_val (F : Finset (Cell n)) (D : ℕ) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (c : Cell n) :
    (copyOf F D a b hinj c).2.val = rank F a b c / D := rfl

/-- Every copy has at most `D` cells: their ranks are distinct and lie in `[iD, iD + D)`. -/
theorem copyOf_card (F : Finset (Cell n)) (D : ℕ) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (hD : 0 < D) (v : Copy n) :
    (F.filter fun c => copyOf F D a b hinj c = v).card ≤ D := by
  have h := Finset.card_le_card_of_injOn
    (s := F.filter fun c => copyOf F D a b hinj c = v)
    (t := Finset.Ico (v.2.val * D) (v.2.val * D + D)) (rank F a b) ?_ ?_
  · simpa using h
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
    obtain ⟨-, rfl⟩ := hc
    simp only [copyOf_snd_val, Finset.coe_Ico, Set.mem_Ico]
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hD⟩
  · intro c hc c' hc' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc hc'
    exact rank_inj F a b hinj hc.1 hc'.1 (congrArg Prod.fst (hc.2.trans hc'.2.symm)) h

/-- The copies of a vertex `x` with `d` cells have indices below `⌈d/D⌉`. -/
theorem copyOf_fiber_card (F : Finset (Cell n)) (D : ℕ) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (hD : 0 < D) (x : Fin n) :
    ((F.image (copyOf F D a b hinj)).filter fun v => v.1 = x).card ≤
      ((F.filter fun c => a c = x).card + D - 1) / D := by
  have h := Finset.card_le_card_of_injOn
    (s := (F.image (copyOf F D a b hinj)).filter fun v => v.1 = x)
    (t := Finset.range (((F.filter fun c => a c = x).card + D - 1) / D))
    (fun v => v.2.val) ?_ ?_
  · simpa using h
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_image, Set.mem_ofPred_eq] at hv
    obtain ⟨⟨c, hc, rfl⟩, hx⟩ := hv
    simp only [copyOf_fst] at hx
    subst hx
    simp only [copyOf_snd_val, Finset.coe_range, Set.mem_Iio]
    have hr := rank_lt_deg F a b hc
    rw [Nat.div_lt_iff_lt_mul hD]
    have h2 := Nat.lt_div_mul_add hD (a := (F.filter fun c' => a c' = a c).card + D - 1)
    omega
  · intro v hv v' hv' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hv'
    exact Prod.ext (hv.2.trans hv'.2.symm) (Fin.ext h)

/-- There are at most `2n` copies: at most `∑_x ⌈d_x/D⌉ ≤ f/D + n ≤ 2n`, since `f ≤ nD`. -/
theorem copyOf_image_card (F : Finset (Cell n)) (D : ℕ) (a b : Cell n → Fin n)
    (hinj : ∀ c c', a c = a c' → b c = b c' → c = c') (hD : 0 < D) (hF : F.card ≤ n * D) :
    (F.image (copyOf F D a b hinj)).card ≤ 2 * n := by
  have hsum : ∑ x : Fin n, (F.filter fun c => a c = x).card = F.card :=
    (Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ (a c))).symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Copy n => v.1) (t := Finset.univ)
    (fun v _ => Finset.mem_univ v.1)]
  refine (Finset.sum_le_sum fun x _ => copyOf_fiber_card F D a b hinj hD x).trans ?_
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [Finset.mul_sum]
  calc ∑ x : Fin n, D * (((F.filter fun c => a c = x).card + D - 1) / D)
      ≤ ∑ x : Fin n, ((F.filter fun c => a c = x).card + (D - 1)) :=
        Finset.sum_le_sum fun x _ => by
          have := Nat.mul_div_le ((F.filter fun c => a c = x).card + D - 1) D
          omega
    _ = F.card + n * (D - 1) := by
        rw [Finset.sum_add_distrib, hsum]; simp
    _ ≤ D * (2 * n) := by
        have h1 : n * (D - 1) ≤ n * D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have h2 : D * (2 * n) = n * D + n * D := by ring
        omega

/-- `f ≤ n ⌈f/n⌉`. -/
theorem le_mul_ceil (f : ℕ) {n : ℕ} (hn : 0 < n) : f ≤ n * ((f + n - 1) / n) := by
  have h := Nat.lt_div_mul_add hn (a := f + n - 1)
  have h2 : (f + n - 1) / n * n = n * ((f + n - 1) / n) := Nat.mul_comm _ _
  omega

/-- `n (⌈f/n⌉ - 1) < f` for `f > 0`. -/
theorem mul_ceil_pred_lt {f : ℕ} (hf : 0 < f) {n : ℕ} (hn : 0 < n) :
    n * ((f + n - 1) / n - 1) < f := by
  have h := Nat.mul_div_le (f + n - 1) n
  have h2 : n * ((f + n - 1) / n - 1) = n * ((f + n - 1) / n) - n := by
    rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- `⌈f/n⌉ > 0` for `f > 0`. -/
theorem ceil_pos {f : ℕ} (hf : 0 < f) {n : ℕ} (hn : 0 < n) : 0 < (f + n - 1) / n :=
  Nat.div_pos (by omega) hn

/-- A nonempty set of cells forces `n > 0`. -/
theorem pos_of_nonempty {F : Finset (Cell n)} (hF : F.Nonempty) : 0 < n := by
  obtain ⟨c, -⟩ := hF
  exact c.1.pos

end MkTable

open MkTable

/-- The residual table with cells `F`, capacity `D = ⌈f/n⌉`, and the left copies and stars of
Section 4.2: the cells with a given left endpoint, ordered by their right endpoint, are cut into
consecutive groups of `D` cells, and likewise for the cells with a given right endpoint. -/
def mkTable {n : ℕ} (F : Finset (Cell n)) (hne : ∀ c ∈ F, c.1 ≠ c.2) (hF : F.Nonempty) :
    Table n where
  F := F
  D := (F.card + n - 1) / n
  head := copyOf F ((F.card + n - 1) / n) Prod.fst Prod.snd (fun _ _ h1 h2 => Prod.ext h1 h2)
  star := copyOf F ((F.card + n - 1) / n) Prod.snd Prod.fst (fun _ _ h1 h2 => Prod.ext h2 h1)
  D_pos := ceil_pos hF.card_pos (pos_of_nonempty hF)
  ne := hne
  head_fst := fun _ _ => rfl
  star_fst := fun _ _ => rfl
  head_card := copyOf_card F _ _ _ _ (ceil_pos hF.card_pos (pos_of_nonempty hF))
  star_card := copyOf_card F _ _ _ _ (ceil_pos hF.card_pos (pos_of_nonempty hF))
  heads_card := copyOf_image_card F _ _ _ _ (ceil_pos hF.card_pos (pos_of_nonempty hF))
    (le_mul_ceil F.card (pos_of_nonempty hF))
  stars_card := copyOf_image_card F _ _ _ _ (ceil_pos hF.card_pos (pos_of_nonempty hF))
    (le_mul_ceil F.card (pos_of_nonempty hF))

@[simp] theorem mkTable_F {n : ℕ} (F : Finset (Cell n)) (hne : ∀ c ∈ F, c.1 ≠ c.2)
    (hF : F.Nonempty) : (mkTable F hne hF).F = F := rfl

theorem mkTable_D {n : ℕ} (F : Finset (Cell n)) (hne : ∀ c ∈ F, c.1 ≠ c.2)
    (hF : F.Nonempty) : (mkTable F hne hF).D = (F.card + n - 1) / n := rfl

theorem mkTable_D_bounds {n : ℕ} (F : Finset (Cell n)) (hne : ∀ c ∈ F, c.1 ≠ c.2)
    (hF : F.Nonempty) :
    F.card ≤ n * (mkTable F hne hF).D ∧ n * ((mkTable F hne hF).D - 1) < F.card :=
  ⟨le_mul_ceil F.card (pos_of_nonempty hF), mul_ceil_pred_lt hF.card_pos (pos_of_nonempty hF)⟩

/-- The head of a cell: its left endpoint and `⌊rank / D⌋`, where the rank counts the cells of
`F` with the same left endpoint and a smaller right endpoint. -/
theorem mkTable_head {n : ℕ} (F : Finset (Cell n)) (hne : ∀ c ∈ F, c.1 ≠ c.2)
    (hF : F.Nonempty) (c : Cell n) :
    ((mkTable F hne hF).head c).1 = c.1 ∧
      ((mkTable F hne hF).head c).2.val =
        (F.filter fun c' => c'.1 = c.1 ∧ c'.2 < c.2).card / ((F.card + n - 1) / n) :=
  ⟨rfl, rfl⟩

/-- The star of a cell: its right endpoint and `⌊rank' / D⌋`, where the rank counts the cells of
`F` with the same right endpoint and a smaller left endpoint. -/
theorem mkTable_star {n : ℕ} (F : Finset (Cell n)) (hne : ∀ c ∈ F, c.1 ≠ c.2)
    (hF : F.Nonempty) (c : Cell n) :
    ((mkTable F hne hF).star c).1 = c.2 ∧
      ((mkTable F hne hF).star c).2.val =
        (F.filter fun c' => c'.2 = c.2 ∧ c'.1 < c.1).card / ((F.card + n - 1) / n) :=
  ⟨rfl, rfl⟩

end GenSort
