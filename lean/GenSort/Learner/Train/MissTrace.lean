import GenSort.Learner.Train.Basic
import GenSort.Tools.Shatter

/-!
# Lemma 5.2: the candidate rules and their traces

* `Miss.candRule T o pilots refs ret`: the ideal correction `C*` computed with an arbitrary list
  `ret` of retained stars (`Miss.cstar_trainOut`).
* `Miss.candFam T o pilots refs I e`: the rules `C(I, σ)` for all orderings `σ` of a set `I` of
  record indices; it depends on the records `e` only through the records at `I`
  (`Miss.candFam_congr`).
* `Miss.card_traces_le`: on a set `S` of cells the family `candFam … I e` has at most
  `∑_{j ≤ |I| + 1} C(b₀ |S|, j)` traces.

The trace bound follows the paper.  Ranks are encoded by vectors: `x` ranks strictly above `z`
for the ordering `σ` iff `⟨w_σ, φ(x) - φ(z)⟩ > 0` (`Miss.exists_halfspace`), where the first
coordinate carries the identifiers and the coordinate of `r ∈ I` carries the bit of the star of
the record `r`, with weight `2^{|I| - l + 1}` (times a scale) at the `l`-th element of `σ`.
Then Fact 2.3 (`halfspace_patterns_ncard_le`) counts the sign patterns of the `b₀ |S|` vectors
that belong to the references of the cells of `S`.  (Identifiers are used as integers and the
weights of the bits are scaled by `n²` instead of scaling the identifiers into `(0, 1)`.)
-/

noncomputable section

namespace GenSort

namespace Miss

variable {n : ℕ}

/-! ### Candidate rules -/

open Classical in
/-- The ideal correction for an arbitrary list `ret` of retained stars: the cells at flagged
stars, the cells of left copies marked with respect to `ret`, and the cells flipped by the rank
correction for `ret`. -/
def candRule (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (ret : List (Copy n)) : Finset (Cell n) :=
  T.F.filter fun c =>
    T.flagged o pilots (T.star c) ∨ T.marked o ret (T.head c) ∨ c ∈ rankFlipOf T ret refs

theorem mem_candRule (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (ret : List (Copy n)) (c : Cell n) :
    c ∈ candRule T o pilots refs ret ↔ c ∈ T.F ∧
      (T.flagged o pilots (T.star c) ∨ T.marked o ret (T.head c) ∨ c ∈ rankFlipOf T ret refs) := by
  classical
  simp [candRule]

/-- `Finset.mem_filter` with the decidability instance as an explicit argument, so that it
applies to a filter built with any instance. -/
theorem mem_filter_inst {α : Type} (s : Finset α) (p : α → Prop) (inst : DecidablePred p)
    (a : α) : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

/-- The ideal correction of a complete class is the candidate rule of the retained list. -/
theorem cstar_trainOut (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (e : Fin N → Cell n) :
    T.cstar o (trainOut T o pilots refs e) = candRule T o pilots refs (retOf T o pilots e) := by
  ext c
  rw [mem_candRule]
  unfold Table.cstar
  exact mem_filter_inst _ _ _ _

/-- Marks depend only on the set of retained stars. -/
theorem marked_congr (T : Table n) (o : Fin n → Fin n → Bool) {ret ret' : List (Copy n)}
    (h : ∀ v, v ∈ ret ↔ v ∈ ret') (x : Copy n) : T.marked o ret x ↔ T.marked o ret' x := by
  unfold Table.marked
  simp only [h]

/-- The candidate rules `C(I, σ)` for all orderings `σ` of the set `I` of record indices. -/
def candFam (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (I : Finset (Fin N)) (e : Fin N → Cell n) :
    Finset (Finset (Cell n)) :=
  (Finset.univ.filter fun l : {l : List (Fin N) // l.Nodup} => l.1.toFinset = I).image
    fun l => candRule T o pilots refs (l.1.map fun i => T.star (e i))

theorem mem_candFam (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (I : Finset (Fin N)) (e : Fin N → Cell n)
    (C : Finset (Cell n)) :
    C ∈ candFam T o pilots refs I e ↔ ∃ l : List (Fin N), l.Nodup ∧ l.toFinset = I ∧
      C = candRule T o pilots refs (l.map fun i => T.star (e i)) := by
  unfold candFam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.1, l.2, (Finset.mem_filter.mp hl).2, rfl⟩
  · rintro ⟨l, hnd, hI, rfl⟩
    exact ⟨⟨l, hnd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩

/-- The family of candidate rules of `I` depends only on the records at `I`. -/
theorem candFam_congr (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (I : Finset (Fin N)) (e e' : Fin N → Cell n)
    (h : ∀ i ∈ I, e i = e' i) : candFam T o pilots refs I e = candFam T o pilots refs I e' := by
  unfold candFam
  refine Finset.image_congr fun l hl => ?_
  have hlI : l.1.toFinset = I := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
  have hmap : (l.1.map fun i => T.star (e i)) = l.1.map fun i => T.star (e' i) := by
    refine List.map_congr_left fun i hi => ?_
    rw [h i (hlI ▸ List.mem_toFinset.mpr hi)]
  show candRule T o pilots refs _ = candRule T o pilots refs _
  rw [hmap]

/-! ### Fact 2.3 for vectors indexed by an arbitrary finite type -/

/-- `halfspace_patterns_ncard_le` for vectors in `ℝ^ι`, `ι` a finite type. -/
theorem halfspace_patterns_ncard_le' {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (z : κ → ι → ℝ) :
    {P : Finset κ | ∃ w : ι → ℝ, ∀ k, k ∈ P ↔ 0 < ∑ i, w i * z k i}.ncard
      ≤ ∑ j ∈ Finset.range (Fintype.card ι + 1), (Fintype.card κ).choose j := by
  classical
  have h := halfspace_patterns_ncard_le
    (fun k (j : Fin (Fintype.card ι)) => z k ((Fintype.equivFin ι).symm j))
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext P
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun j => w ((Fintype.equivFin ι).symm j), fun k => ?_⟩
    rw [hw k, Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => w i * z k i)]
  · rintro ⟨w, hw⟩
    refine ⟨fun i => w (Fintype.equivFin ι i), fun k => ?_⟩
    rw [hw k, ← Equiv.sum_comp (Fintype.equivFin ι).symm
      (fun i => w (Fintype.equivFin ι i) * z k i)]
    simp only [Equiv.apply_symm_apply]

/-! ### Ranks as signs of linear functionals -/

theorem copyId_lt (x : Copy n) : copyId x < n * n := by
  unfold copyId
  have h1 : (x.1.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n x.1.isLt
  have h2 := x.2.isLt
  rw [Nat.add_mul] at h1
  omega

theorem abs_copyId_sub_lt (x y : Copy n) :
    |(copyId y : ℝ) - copyId x| < (n : ℝ) * n := by
  have hx : (copyId x : ℝ) < (n : ℝ) * n := by exact_mod_cast copyId_lt x
  have hy : (copyId y : ℝ) < (n : ℝ) * n := by exact_mod_cast copyId_lt y
  have hx0 : (0 : ℝ) ≤ copyId x := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ copyId y := Nat.cast_nonneg _
  rw [abs_lt]
  constructor <;> linarith

/-- The bit of the left copy `x` at the star `v`, as a real number. -/
def bit (T : Table n) (v x : Copy n) : ℝ := if x ∈ T.N v then 1 else 0

/-- The weighted sum of the differences of the bits of `y` and `x` along a list of stars: the
star with `m` later stars in the list has weight `K 2^{m+1}`. -/
def lexSum (T : Table n) (K : ℝ) (x y : Copy n) : List (Copy n) → ℝ
  | [] => 0
  | v :: l => K * 2 ^ (l.length + 1) * (bit T v y - bit T v x) + lexSum T K x y l

/-- Each weight exceeds the sum of the later ones plus the difference of the identifiers, so the
sign of the weighted sum is decided lexicographically: `x` ranks strictly above `y` iff the sum
is positive. -/
theorem lexSum_spec (T : Table n) (K : ℝ) (x y : Copy n)
    (hK : |(copyId y : ℝ) - copyId x| < K) (l : List (Copy n)) :
    |(copyId y : ℝ) - copyId x + lexSum T K x y l| < K * 2 ^ (l.length + 1) - K ∧
      (0 < (copyId y : ℝ) - copyId x + lexSum T K x y l ↔ rankAbove T l x y) := by
  have hK0 : 0 < K := lt_of_le_of_lt (abs_nonneg _) hK
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · have h : K * 2 ^ (([] : List (Copy n)).length + 1) - K = K := by
        simp only [List.length_nil, zero_add, pow_one]
        ring
      rw [h]
      simpa [lexSum] using hK
    · rw [rankAbove_nil]
      simp [lexSum]
  | cons v l ih =>
    obtain ⟨hb, hiff⟩ := ih
    set s := (copyId y : ℝ) - copyId x + lexSum T K x y l with hs
    set W := K * 2 ^ (l.length + 1) with hW
    have hW0 : 0 < W := by positivity
    have hW2 : K * 2 ^ ((v :: l).length + 1) = 2 * W := by
      rw [List.length_cons, hW]
      ring
    have htot : (copyId y : ℝ) - copyId x + lexSum T K x y (v :: l)
        = W * (bit T v y - bit T v x) + s := by
      rw [hs, hW]
      simp only [lexSum]
      ring
    rw [htot, hW2, rankAbove_cons]
    rw [abs_lt] at hb ⊢
    by_cases hx : x ∈ T.N v <;> by_cases hy : y ∈ T.N v
    · have hd : bit T v y - bit T v x = 0 := by simp [bit, hx, hy]
      rw [hd, mul_zero, zero_add]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hiff]
      simp [hx, hy]
    · have hd : bit T v y - bit T v x = -1 := by simp [bit, hx, hy]
      rw [hd]
      refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => ?_⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd hx h1
      · exact absurd (h1.mp hx) hy
    · have hd : bit T v y - bit T v x = 1 := by simp [bit, hx, hy]
      rw [hd]
      exact ⟨⟨by linarith, by linarith⟩, fun _ => Or.inl ⟨hx, hy⟩, fun _ => by linarith⟩
    · have hd : bit T v y - bit T v x = 0 := by simp [bit, hx, hy]
      rw [hd, mul_zero, zero_add]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hiff]
      simp [hx, hy]

/-- The weights of a duplicate-free list of record indices: the weighted sum along the list of
their stars is a sum over the set of the indices. -/
theorem exists_weights (T : Table n) (K : ℝ) {N : ℕ} (e : Fin N → Cell n) (l : List (Fin N))
    (hl : l.Nodup) :
    ∃ w : Fin N → ℝ, ∀ x y : Copy n,
      ∑ i ∈ l.toFinset, w i * (bit T (T.star (e i)) y - bit T (T.star (e i)) x)
        = lexSum T K x y (l.map fun i => T.star (e i)) := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun x y => by simp [lexSum]⟩
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨w, hw⟩ := ih hl'
    refine ⟨fun j => if j = i then K * 2 ^ (l.length + 1) else w j, fun x y => ?_⟩
    have hi' : i ∉ l.toFinset := fun h => hi (List.mem_toFinset.mp h)
    rw [List.toFinset_cons, Finset.sum_insert hi', List.map_cons]
    simp only [lexSum, List.length_map, ite_true]
    congr 1
    rw [← hw x y]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi' (h ▸ hj)
    rw [ite_eq_right hji]

/-- The vector `φ(y) - φ(x)` of two left copies: the difference of the identifiers, and the
differences of the bits at the stars of the records in `I`. -/
def vec (T : Table n) {N : ℕ} (e : Fin N → Cell n) (I : Finset (Fin N)) (x y : Copy n) :
    Option {i : Fin N // i ∈ I} → ℝ
  | none => (copyId y : ℝ) - copyId x
  | some i => bit T (T.star (e i.1)) y - bit T (T.star (e i.1)) x

/-- **Ranks are signs of linear functionals.**  For every ordering `l` of `I` there is a weight
vector `W` such that `x` ranks strictly above `y` for the list of the stars of `l` iff
`⟨W, φ(y) - φ(x)⟩ > 0`. -/
theorem exists_halfspace (T : Table n) {N : ℕ} (e : Fin N → Cell n) (I : Finset (Fin N))
    (l : List (Fin N)) (hl : l.Nodup) (hI : l.toFinset = I) :
    ∃ W : Option {i : Fin N // i ∈ I} → ℝ, ∀ x y : Copy n,
      (0 < ∑ i, W i * vec T e I x y i) ↔ rankAbove T (l.map fun i => T.star (e i)) x y := by
  subst hI
  obtain ⟨w, hw⟩ := exists_weights T ((n : ℝ) * n) e l hl
  refine ⟨fun i => match i with
    | none => 1
    | some i => w i.1, fun x y => ?_⟩
  rw [Fintype.sum_option]
  simp only [vec, one_mul]
  rw [Finset.sum_coe_sort l.toFinset
    (fun i => w i * (bit T (T.star (e i)) y - bit T (T.star (e i)) x)), hw x y]
  exact (lexSum_spec T _ x y (abs_copyId_sub_lt x y) _).2

/-! ### The traces of the candidate rules -/

/-- The vector that decides one reference of one cell: `φ(y) - φ(x)` for the head `x` of the cell
and the content `y` of the slot of the reference, and `0` for a blank slot. -/
def zvec (T : Table n) (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (e : Fin N → Cell n)
    (I : Finset (Fin N)) (p : Cell n × Fin b0) : Option {i : Fin N // i ∈ I} → ℝ :=
  match T.slot (T.star p.1) (refs (T.star p.1) p.2) with
  | none => fun _ => 0
  | some y => vec T e I (T.head p.1) y

/-- One reference lets a cell be flipped iff its slot is blank or its vector is on the positive
side of the weight vector of the ordering. -/
theorem aboveSlot_iff_pos (T : Table n) (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ}
    (e : Fin N → Cell n) (I : Finset (Fin N)) (ret : List (Copy n))
    (W : Option {i : Fin N // i ∈ I} → ℝ)
    (hW : ∀ x y : Copy n, (0 < ∑ i, W i * vec T e I x y i) ↔ rankAbove T ret x y)
    (c : Cell n) (r : Fin b0) :
    aboveSlot T ret (T.head c) (T.slot (T.star c) (refs (T.star c) r)) ↔
      (T.slot (T.star c) (refs (T.star c) r) = none ∨ 0 < ∑ i, W i * zvec T refs e I (c, r) i) := by
  unfold zvec
  cases h : T.slot (T.star c) (refs (T.star c) r) with
  | none => simp
  | some y =>
    simp only [aboveSlot_some, reduceCtorEq, false_or]
    exact (hW _ _).symm

/-- **The trace bound of Lemma 5.2.**  On a set `S` of cells, the candidate rules of a set `I` of
records have at most `∑_{j ≤ |I| + 1} C(b₀ |S|, j)` distinct traces. -/
theorem card_traces_le (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (I : Finset (Fin N)) (e : Fin N → Cell n)
    (S : Finset (Cell n)) :
    ((candFam T o pilots refs I e).image fun C => C ∩ S).card
      ≤ ∑ j ∈ Finset.range (I.card + 1 + 1), (S.card * b0).choose j := by
  classical
  -- the sign patterns of the vectors of the references of the cells of `S`
  set pats : Finset (Finset {p : Cell n × Fin b0 // p ∈ S ×ˢ (Finset.univ : Finset (Fin b0))}) :=
    Finset.univ.filter fun P => ∃ w : Option {i : Fin N // i ∈ I} → ℝ,
      ∀ k, k ∈ P ↔ 0 < ∑ i, w i * zvec T refs e I k.1 i with hpats
  have hcard : pats.card ≤ ∑ j ∈ Finset.range (I.card + 1 + 1), (S.card * b0).choose j := by
    have h := halfspace_patterns_ncard_le'
      (fun (k : {p : Cell n × Fin b0 // p ∈ S ×ˢ (Finset.univ : Finset (Fin b0))}) =>
        zvec T refs e I k.1)
    rw [Fintype.card_option, Fintype.card_coe, Fintype.card_coe, Finset.card_product,
      Finset.card_univ, Fintype.card_fin] at h
    have hset : {P : Finset {p : Cell n × Fin b0 // p ∈ S ×ˢ (Finset.univ : Finset (Fin b0))} |
        ∃ w : Option {i : Fin N // i ∈ I} → ℝ, ∀ k, k ∈ P ↔ 0 < ∑ i, w i * zvec T refs e I k.1 i}
        = (pats : Set _) := by
      ext P
      simp [hpats]
    rw [hset, Set.ncard_coe_finset] at h
    exact h
  -- the trace as a function of the pattern
  set ret0 : List (Copy n) := I.toList.map fun i => T.star (e i) with hret0
  set Φ : Finset {p : Cell n × Fin b0 // p ∈ S ×ˢ (Finset.univ : Finset (Fin b0))}
      → Finset (Cell n) := fun P =>
    S.filter fun c => c ∈ T.F ∧ (T.flagged o pilots (T.star c) ∨ T.marked o ret0 (T.head c) ∨
      ∀ r : Fin b0, T.slot (T.star c) (refs (T.star c) r) = none ∨
        ∃ h : (c, r) ∈ S ×ˢ (Finset.univ : Finset (Fin b0)), (⟨(c, r), h⟩ : {p // p ∈ _}) ∈ P)
    with hΦ
  have hsub : ((candFam T o pilots refs I e).image fun C => C ∩ S) ⊆ pats.image Φ := by
    intro X hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨l, hlnd, hlI, rfl⟩ := (mem_candFam T o pilots refs I e C).mp hC
    obtain ⟨W, hW⟩ := exists_halfspace T e I l hlnd hlI
    have hmark : ∀ x, T.marked o (l.map fun i => T.star (e i)) x ↔ T.marked o ret0 x := by
      intro x
      refine marked_congr T o (fun v => ?_) x
      rw [hret0, List.mem_map, List.mem_map]
      refine exists_congr fun i => and_congr_left fun _ => ?_
      rw [Finset.mem_toList, ← hlI, List.mem_toFinset]
    refine Finset.mem_image.mpr
      ⟨Finset.univ.filter (fun p => 0 < ∑ i, W i * zvec T refs e I p.1 i), ?_, ?_⟩
    · rw [hpats, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, W, fun k => by simp⟩
    · ext c
      simp only [hΦ, Finset.mem_filter, Finset.mem_inter, mem_candRule, mem_rankFlipOf,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcS, hcF, h⟩
        refine ⟨⟨hcF, ?_⟩, hcS⟩
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((hmark _).mpr h))
        · refine Or.inr (Or.inr ⟨hcF, fun r => ?_⟩)
          rw [aboveSlot_iff_pos T refs e I _ W hW c r]
          rcases h r with h | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
      · rintro ⟨⟨hcF, h⟩, hcS⟩
        refine ⟨hcS, hcF, ?_⟩
        rcases h with h | h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ((hmark _).mp h))
        · refine Or.inr (Or.inr fun r => ?_)
          rcases (aboveSlot_iff_pos T refs e I _ W hW c r).mp (h r) with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨Finset.mem_product.mpr ⟨hcS, Finset.mem_univ r⟩, h'⟩
  calc ((candFam T o pilots refs I e).image fun C => C ∩ S).card
      ≤ (pats.image Φ).card := Finset.card_le_card hsub
    _ ≤ pats.card := Finset.card_image_le
    _ ≤ _ := hcard

end Miss

end GenSort
