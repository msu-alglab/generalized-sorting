import GenSort.Learner.TrainSpec
import GenSort.Tools.Records
import GenSort.Tools.Depth

/-!
# Training of one class (Section 5): definitions and the simulation lemmas

This file defines the training procedure `train T m` of one class with residual table `T` and
batch size `m`, in two forms:

* a pure function `trainFn T m o pilots refs batch : TrainOut n` of the oracle `o` and of the
  three random draws (pilots, references, batch), built from small definitions that follow the
  paragraphs of Section 5 (records, flags, head tests, scan, bit ranks, slots, rank correction);
* a randomized comparison algorithm `train T m : Alg (Fin n) (TrainOut n)`, which samples the
  draws, compares the cells of the batch, the cells needed for the flags of the record stars and
  the cells of the head tests, and computes its output from the answers only.

The simulation lemmas `train_E`, `train_E_prod`, `train_cost_eq`, `train_outs`, `train_legal`
reduce every statement about `train` to a statement about `trainFn` and the three independent
draws.  See `NOTES.md` in this directory for a one-page description.

Constants: `N = NOf n T.D` records are used, the scan threshold is `k = kOf T.D`, a left copy is
a pilot with probability `min(1, h₀/D)`, and every star has `b₀` references.
-/

noncomputable section

namespace GenSort

variable {n : ℕ}

/-! ### Identifiers of copies, a default cell -/

/-- The identifier of a copy: copies are ordered lexicographically as pairs
(vertex, index of the copy). -/
def copyId (x : Copy n) : ℕ := x.1.val * n + x.2.val

theorem copyId_injective : Function.Injective (copyId (n := n)) := by
  intro x z h
  unfold copyId at h
  have hx := x.2.isLt
  have hz := z.2.isLt
  have h1 : x.1.val = z.1.val := by
    rcases Nat.lt_trichotomy x.1.val z.1.val with hlt | heq | hgt
    · have : (x.1.val + 1) * n ≤ z.1.val * n := Nat.mul_le_mul_right n hlt
      rw [Nat.add_mul] at this
      omega
    · exact heq
    · have : (z.1.val + 1) * n ≤ x.1.val * n := Nat.mul_le_mul_right n hgt
      rw [Nat.add_mul] at this
      omega
  have h2 : x.2.val = z.2.val := by
    rw [h1] at h
    omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- A default cell, when `n > 0`.  It is only used to pad `firstRecs`; the padding is never
read when the class is complete. -/
@[instance_reducible]
def cellInh (hn : 0 < n) : Inhabited (Cell n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩

theorem Table.n_pos (T : Table n) (hF : T.F.Nonempty) : 0 < n := by
  obtain ⟨c, _⟩ := hF
  exact c.1.pos

/-- The left copy `x` is a head of the star `v`. -/
theorem Table.mem_N (T : Table n) (v x : Copy n) :
    x ∈ T.N v ↔ ∃ c ∈ T.F, T.star c = v ∧ T.head c = x := by
  simp [Table.N, and_assoc]

/-! ### The random draws -/

/-- One pilot coin with natural weights: `true` with weight `min(h₀, D)` out of `D`. -/
def pilotND (T : Table n) : NDist Bool where
  w b := if b then min h0 T.D else T.D - min h0 T.D
  pos := by
    have := T.D_pos
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    omega

/-- One pilot coin: `true` with probability `min(1, h₀/D)`. -/
def pilotDist (T : Table n) : Dist Bool := (pilotND T).toDist

/-- The pilots, with natural weights: every copy independently. -/
def pilotsND (T : Table n) : NDist (Copy n → Bool) := NDist.pi fun _ => pilotND T

/-- The distribution of the pilots: every copy is a pilot independently with probability
`min(1, h₀/D)`. -/
def pilotsDist (T : Table n) : Dist (Copy n → Bool) := Dist.pi fun _ => pilotDist T

theorem pilotsND_toDist (T : Table n) : (pilotsND T).toDist = pilotsDist T :=
  NDist.pi_toDist _

/-- A uniform slot of a star, with natural weights. -/
def slotND (T : Table n) : NDist (Fin T.D) :=
  NDist.uniformOn Finset.univ ⟨⟨0, T.D_pos⟩, Finset.mem_univ _⟩

/-- A uniform slot of a star. -/
def slotDist (T : Table n) : Dist (Fin T.D) :=
  Dist.uniformOn Finset.univ ⟨⟨0, T.D_pos⟩, Finset.mem_univ _⟩

theorem slotND_toDist (T : Table n) : (slotND T).toDist = slotDist T :=
  NDist.uniformOn_toDist _ _

/-- The references, with natural weights. -/
def refsND (T : Table n) : NDist (Copy n → Fin b0 → Fin T.D) :=
  NDist.pi fun _ => NDist.pi fun _ => slotND T

/-- The distribution of the references: every copy has `b₀` independent uniform slots (only the
references of stars are used). -/
def refsDist (T : Table n) : Dist (Copy n → Fin b0 → Fin T.D) :=
  Dist.pi fun _ => Dist.pi fun _ => slotDist T

theorem refsND_toDist (T : Table n) : (refsND T).toDist = refsDist T := by
  unfold refsND refsDist
  simp only [NDist.pi_toDist, slotND_toDist]

/-- The batch, with natural weights. -/
def batchND (T : Table n) (hF : T.F.Nonempty) (m : ℕ) : NDist (Fin m → Cell n) :=
  (NDist.uniformOn T.F hF).iid m

/-- The distribution of the batch: `m` independent uniform cells of `T.F`. -/
def batchDist (T : Table n) (hF : T.F.Nonempty) (m : ℕ) : Dist (Fin m → Cell n) :=
  (Dist.uniformOn T.F hF).iid m

theorem batchND_toDist (T : Table n) (hF : T.F.Nonempty) (m : ℕ) :
    (batchND T hF m).toDist = batchDist T hF m := by
  unfold batchND batchDist
  rw [NDist.iid_toDist, NDist.uniformOn_toDist]

/-! ### Records -/

/-- The first `N = NOf n T.D` records of the batch (its positive cells, in order), if the batch
has at least `N` records; `none` if the class is incomplete.  See `trainRecs_eq`. -/
def trainRecs (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ} (batch : Fin m → Cell n) :
    Option (Fin (NOf n T.D) → Cell n) :=
  if hn : 0 < n then
    haveI : Inhabited (Cell n) := cellInh hn
    if NOf n T.D ≤ (recs batch (T.B o)).length then
      some (firstRecs batch (T.B o) (NOf n T.D))
    else none
  else none

/-- `trainRecs` in terms of `recs` and `firstRecs`, for any choice of the default cell. -/
theorem trainRecs_eq [Inhabited (Cell n)] (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ}
    (batch : Fin m → Cell n) :
    trainRecs T o batch =
      if NOf n T.D ≤ (recs batch (T.B o)).length then
        some (firstRecs batch (T.B o) (NOf n T.D))
      else none := by
  have hn : 0 < n := (default : Cell n).1.pos
  unfold trainRecs
  rw [dite_eq_left hn]
  by_cases h : NOf n T.D ≤ (recs batch (T.B o)).length
  · rw [ite_eq_left h, ite_eq_left h]
    congr 1
    funext j
    have hj : j.val < (recs batch (T.B o)).length := lt_of_lt_of_le j.isLt h
    simp only [firstRecs, List.getD_eq_getElem _ _ hj]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ### Flags -/

/-- `Table.flagged` as a Boolean. -/
def Table.flaggedB (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (v : Copy n) : Bool :=
  decide (∃ c ∈ T.F, T.star c = v ∧ pilots (T.head c) = true ∧ cellPos o c = true)

theorem Table.flaggedB_iff (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (v : Copy n) : T.flaggedB o pilots v = true ↔ T.flagged o pilots v := by
  simp [Table.flaggedB, Table.flagged]

theorem Table.flaggedB_eq_false_iff (T : Table n) (o : Fin n → Fin n → Bool)
    (pilots : Copy n → Bool) (v : Copy n) :
    T.flaggedB o pilots v = false ↔ ¬ T.flagged o pilots v := by
  rw [← T.flaggedB_iff, Bool.not_eq_true]

/-- The unflagged records among `e 0, …, e (N-1)`: those whose star is not flagged. -/
def unflagged (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) : Finset (Fin N) :=
  Finset.univ.filter fun j => T.flaggedB o pilots (T.star (e j)) = false

theorem mem_unflagged (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) (j : Fin N) :
    j ∈ unflagged T o pilots e ↔ ¬ T.flagged o pilots (T.star (e j)) := by
  simp [unflagged, T.flaggedB_eq_false_iff]

/-! ### Head tests -/

/-- The arcs of the head tests among the records in `U`: `j → l` for `j ≠ l` in `U` such that
the head `x_j` of record `j` is a head of the star `v_l` of record `l` and the cell of `x_j` at
`v_l` is negative. -/
def headArcs (T : Table n) (o : Fin n → Fin n → Bool) {N : ℕ} (U : Finset (Fin N))
    (e : Fin N → Cell n) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun a => a.1 ∈ U ∧ a.2 ∈ U ∧ a.1 ≠ a.2 ∧
    ∃ c ∈ T.F, T.head c = T.head (e a.1) ∧ T.star c = T.star (e a.2) ∧ cellPos o c = false

theorem mem_headArcs (T : Table n) (o : Fin n → Fin n → Bool) {N : ℕ} (U : Finset (Fin N))
    (e : Fin N → Cell n) (j l : Fin N) :
    (j, l) ∈ headArcs T o U e ↔ j ∈ U ∧ l ∈ U ∧ j ≠ l ∧
      ∃ c ∈ T.F, T.head c = T.head (e j) ∧ T.star c = T.star (e l) ∧ cellPos o c = false := by
  simp [headArcs]

/-- The arcs of the head tests among the unflagged records. -/
def arcs (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) : Finset (Fin N × Fin N) :=
  headArcs T o (unflagged T o pilots e) e

/-! ### The scan -/

/-- The order of the scan for a depth function `dp`: `j` is scanned no later than `l` if `j` is
deeper, or equally deep with `j ≤ l`. -/
def scanLE {N : ℕ} (dp : Fin N → ℕ) (j l : Fin N) : Prop :=
  dp l < dp j ∨ (dp j = dp l ∧ j ≤ l)

instance scanLE.decidableRel {N : ℕ} (dp : Fin N → ℕ) : DecidableRel (scanLE dp) := fun j l => by
  unfold scanLE
  infer_instance

instance scanLE.isTrans {N : ℕ} (dp : Fin N → ℕ) : IsTrans (Fin N) (scanLE dp) where
  trans a b c := by
    unfold scanLE
    rintro (h | ⟨h, h'⟩) (g | ⟨g, g'⟩)
    · exact Or.inl (lt_trans g h)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h ▸ g)
    · exact Or.inr ⟨h.trans g, le_trans h' g'⟩

instance scanLE.antisymm {N : ℕ} (dp : Fin N → ℕ) : Std.Antisymm (scanLE dp) where
  antisymm a b := by
    unfold scanLE
    rintro (h | ⟨h, h'⟩) (g | ⟨g, g'⟩)
    · exact absurd (lt_trans h g) (lt_irrefl _)
    · exact absurd (g ▸ h) (lt_irrefl _)
    · exact absurd (h ▸ g) (lt_irrefl _)
    · exact le_antisymm h' g'

instance scanLE.total {N : ℕ} (dp : Fin N → ℕ) : Std.Total (scanLE dp) where
  total a b := by
    unfold scanLE
    rcases lt_trichotomy (dp a) (dp b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)

/-- The scan order of the records in `U` for the arc set `A`: by decreasing depth, ties by
index.  If the arcs are acyclic, this is a topological order (`depth_lt_of_arc`). -/
def scanOrder {N : ℕ} (A : Finset (Fin N × Fin N)) (U : Finset (Fin N)) : List (Fin N) :=
  U.sort (scanLE (depth A))

/-- The scan with threshold `k`, started with the set `Y` of covered left copies: go through
the list of records; retain the record `j` if its star has more than `k` heads outside `Y`, and
then add all the heads of its star to `Y`.  The result is the list of retained records. -/
def scanList (T : Table n) (k : ℕ) {N : ℕ} (e : Fin N → Cell n) :
    List (Fin N) → Finset (Copy n) → List (Fin N)
  | [], _ => []
  | j :: l, Y =>
    if k < (T.N (T.star (e j)) \ Y).card then
      j :: scanList T k e l (Y ∪ T.N (T.star (e j)))
    else scanList T k e l Y

/-- The set `Y` of covered left copies after the scan of a list of records. -/
def scanCov (T : Table n) (k : ℕ) {N : ℕ} (e : Fin N → Cell n) :
    List (Fin N) → Finset (Copy n) → Finset (Copy n)
  | [], Y => Y
  | j :: l, Y =>
    if k < (T.N (T.star (e j)) \ Y).card then scanCov T k e l (Y ∪ T.N (T.star (e j)))
    else scanCov T k e l Y

/-- The retained records, in scan order, for a set `U` of unflagged records and an arc
set `A`. -/
def retIdxOf (T : Table n) {N : ℕ} (e : Fin N → Cell n) (U : Finset (Fin N))
    (A : Finset (Fin N × Fin N)) : List (Fin N) :=
  scanList T (kOf T.D) e (scanOrder A U) ∅

/-- The retained records, in scan order. -/
def retIdx (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) : List (Fin N) :=
  retIdxOf T e (unflagged T o pilots e) (arcs T o pilots e)

/-- The stars of the retained records, in scan order. -/
def retOf (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) : List (Copy n) :=
  (retIdx T o pilots e).map fun j => T.star (e j)

/-! ### Bit ranks, slots and the rank correction -/

/-- The bit vector of the left copy `x` for a list `ret` of stars: its membership in `N_v` for
the stars `v` of the list, in order. -/
def bitVec (T : Table n) (ret : List (Copy n)) (x : Copy n) : List Bool :=
  ret.map fun v => decide (x ∈ T.N v)

/-- `x` ranks strictly above `z`: the bit vector of `x` is lexicographically smaller (`0` before
`1`), or the bit vectors are equal and `x` has the smaller identifier. -/
def rankAbove (T : Table n) (ret : List (Copy n)) (x z : Copy n) : Prop :=
  bitVec T ret x < bitVec T ret z ∨ (bitVec T ret x = bitVec T ret z ∧ copyId x < copyId z)

instance rankAbove.decidable (T : Table n) (ret : List (Copy n)) (x z : Copy n) :
    Decidable (rankAbove T ret x z) := by
  unfold rankAbove
  infer_instance

/-- The content of the slot `s` of the star `v`: the `s`-th head of `v` in a fixed order, and
blank (`none`) for `s ≥ |N_v|`. -/
def Table.slot (T : Table n) (v : Copy n) (s : Fin T.D) : Option (Copy n) :=
  (T.N v).toList[s.val]?

/-- The left copy `x` ranks strictly above the content of a slot; blank slots rank below every
left copy. -/
def aboveSlot (T : Table n) (ret : List (Copy n)) (x : Copy n) : Option (Copy n) → Prop
  | none => True
  | some z => rankAbove T ret x z

instance aboveSlot.decidable (T : Table n) (ret : List (Copy n)) (x : Copy n)
    (s : Option (Copy n)) : Decidable (aboveSlot T ret x s) := by
  cases s
  · exact isTrue trivial
  · exact rankAbove.decidable T ret x _

@[simp] theorem aboveSlot_none (T : Table n) (ret : List (Copy n)) (x : Copy n) :
    aboveSlot T ret x none ↔ True := Iff.rfl

@[simp] theorem aboveSlot_some (T : Table n) (ret : List (Copy n)) (x z : Copy n) :
    aboveSlot T ret x (some z) ↔ rankAbove T ret x z := Iff.rfl

/-- The rank correction for a list `ret` of stars and references `refs`: the cells of the table
whose head ranks strictly above the content of every reference of their star. -/
def rankFlipOf (T : Table n) (ret : List (Copy n)) (refs : Copy n → Fin b0 → Fin T.D) :
    Finset (Cell n) :=
  T.F.filter fun c =>
    ∀ r : Fin b0, aboveSlot T ret (T.head c) (T.slot (T.star c) (refs (T.star c) r))

theorem mem_rankFlipOf (T : Table n) (ret : List (Copy n)) (refs : Copy n → Fin b0 → Fin T.D)
    (c : Cell n) :
    c ∈ rankFlipOf T ret refs ↔ c ∈ T.F ∧
      ∀ r : Fin b0, aboveSlot T ret (T.head c) (T.slot (T.star c) (refs (T.star c) r)) := by
  simp [rankFlipOf]

/-! ### The output of training as a pure function -/

/-- The output of a complete class, from its records `e`, the set `U` of unflagged records and
the arc set `A`. -/
def outOf (T : Table n) (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ}
    (e : Fin N → Cell n) (U : Finset (Fin N)) (A : Finset (Fin N × Fin N)) : TrainOut n :=
  ⟨true, (retIdxOf T e U A).map fun j => T.star (e j), pilots,
    rankFlipOf T ((retIdxOf T e U A).map fun j => T.star (e j)) refs⟩

/-- The output of a complete class with records `e`. -/
def trainOut (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (e : Fin N → Cell n) : TrainOut n :=
  ⟨true, retOf T o pilots e, pilots, rankFlipOf T (retOf T o pilots e) refs⟩

theorem trainOut_eq_outOf (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (e : Fin N → Cell n) :
    trainOut T o pilots refs e
      = outOf T pilots refs e (unflagged T o pilots e) (arcs T o pilots e) := rfl

/-- The output of an incomplete class. -/
def incompleteOut (pilots : Copy n → Bool) : TrainOut n := ⟨false, [], pilots, ∅⟩

/-- **Training as a pure function** of the oracle and of the draws. -/
def trainFn (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n) : TrainOut n :=
  match trainRecs T o batch with
  | some e => trainOut T o pilots refs e
  | none => incompleteOut pilots

/-- `trainFn` unfolded, for any choice of the default cell: the class is complete iff the batch
has at least `N` records, and then the output is `trainOut` of the first `N` records. -/
theorem trainFn_eq [Inhabited (Cell n)] (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool)
    (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n) :
    trainFn T m o pilots refs batch =
      if NOf n T.D ≤ (recs batch (T.B o)).length then
        trainOut T o pilots refs (firstRecs batch (T.B o) (NOf n T.D))
      else incompleteOut pilots := by
  unfold trainFn
  rw [trainRecs_eq]
  split_ifs <;> rfl

/-! ### The cells that training compares -/

/-- The pairs compared for a set of cells: the cell `c` is compared by the pair `(c.2, c.1)`. -/
def cellPairs (S : Finset (Cell n)) : Finset (Fin n × Fin n) := S.image fun c => (c.2, c.1)

/-- The answers of `o` on the cells of `S` (and `false` elsewhere). -/
def ansOn (S : Finset (Cell n)) (o : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  Alg.knowS (cellPairs S) o

theorem cellPos_ansOn (S : Finset (Cell n)) (o : Fin n → Fin n → Bool) (c : Cell n) :
    cellPos (ansOn S o) c = (decide (c ∈ S) && cellPos o c) := by
  have h : (c.2, c.1) ∈ cellPairs S ↔ c ∈ S := by
    unfold cellPairs
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c', hc', h⟩
      have h1 : c'.2 = c.2 := congrArg Prod.fst h
      have h2 : c'.1 = c.1 := congrArg Prod.snd h
      have : c' = c := Prod.ext h2 h1
      rwa [← this]
    · intro hc
      exact ⟨c, hc, rfl⟩
  simp only [cellPos, ansOn, Alg.knowS, h]

/-- Compare the cells of `S`; return the answers as a function. -/
def askCells (S : Finset (Cell n)) : Alg (Fin n) (Fin n → Fin n → Bool) :=
  Alg.askSet (cellPairs S)

/-- The cells of the batch. -/
def batchCells (T : Table n) {m : ℕ} (batch : Fin m → Cell n) : Finset (Cell n) :=
  T.F.filter fun c => ∃ i, batch i = c

/-- The cells compared for the flags of the stars of the records `e`: the cells of these stars
whose head is a pilot. -/
def flagCells (T : Table n) (pilots : Copy n → Bool) {N : ℕ} (e : Fin N → Cell n) :
    Finset (Cell n) :=
  T.F.filter fun c => pilots (T.head c) = true ∧ ∃ j, T.star c = T.star (e j)

/-- The cells compared by the head tests among the records in `U`: for `j ≠ l` in `U`, the cell
with the head of record `j` and the star of record `l`, if there is one. -/
def headCells (T : Table n) {N : ℕ} (U : Finset (Fin N)) (e : Fin N → Cell n) :
    Finset (Cell n) :=
  T.F.filter fun c => ∃ j ∈ U, ∃ l ∈ U, j ≠ l ∧ T.head c = T.head (e j) ∧ T.star c = T.star (e l)

/-- The number of comparisons of training, as a function of the oracle and the draws: the cells
of the batch and, in a complete class, the cells for the flags and the cells of the head
tests. -/
def trainComps (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (batch : Fin m → Cell n) : ℕ :=
  (batchCells T batch).card +
    match trainRecs T o batch with
    | some e => (flagCells T pilots e).card + (headCells T (unflagged T o pilots e) e).card
    | none => 0

theorem trainComps_eq [Inhabited (Cell n)] (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool)
    (pilots : Copy n → Bool) (batch : Fin m → Cell n) :
    trainComps T m o pilots batch =
      (batchCells T batch).card +
        if NOf n T.D ≤ (recs batch (T.B o)).length then
          (flagCells T pilots (firstRecs batch (T.B o) (NOf n T.D))).card
            + (headCells T (unflagged T o pilots (firstRecs batch (T.B o) (NOf n T.D)))
                (firstRecs batch (T.B o) (NOf n T.D))).card
        else 0 := by
  unfold trainComps
  rw [trainRecs_eq]
  split_ifs <;> rfl

/-! ### The algorithm -/

/-- Training after the draws: compare the cells of the batch; in a complete class, compare the
cells for the flags of the record stars, then the cells of the head tests; compute the output
from the answers. -/
def trainRun (T : Table n) (m : ℕ) (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D)
    (batch : Fin m → Cell n) : Alg (Fin n) (TrainOut n) :=
  askCells (batchCells T batch) >>= fun a1 =>
    match trainRecs T a1 batch with
    | some e =>
      askCells (flagCells T pilots e) >>= fun a2 =>
        askCells (headCells T (unflagged T a2 pilots e) e) >>= fun a3 =>
          pure (outOf T pilots refs e (unflagged T a2 pilots e)
            (headArcs T a3 (unflagged T a2 pilots e) e))
    | none => pure (incompleteOut pilots)

/-- **The training of one class** with residual table `T` on a batch of `m` cells. -/
def train (T : Table n) (m : ℕ) : Alg (Fin n) (TrainOut n) :=
  if hF : T.F.Nonempty then
    Alg.sample (pilotsND T) >>= fun pilots =>
      Alg.sample (refsND T) >>= fun refs =>
        Alg.sample (batchND T hF m) >>= fun batch =>
          trainRun T m pilots refs batch
  else pure (incompleteOut fun _ => false)

/-! ### The answers suffice -/

theorem B_ansOn_batch (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ} (batch : Fin m → Cell n)
    (i : Fin m) :
    batch i ∈ T.B (ansOn (batchCells T batch) o) ↔ batch i ∈ T.B o := by
  simp only [Table.B, Finset.mem_filter, cellPos_ansOn, batchCells, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, _, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ⟨h1, i, rfl⟩, h2⟩

theorem recs_ansOn (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ} (batch : Fin m → Cell n) :
    recs batch (T.B (ansOn (batchCells T batch) o)) = recs batch (T.B o) := by
  unfold recs
  apply List.filter_congr
  intro c hc
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' batch c).mp hc
  exact decide_eq_decide.mpr (B_ansOn_batch T o batch i)

theorem firstRecs_ansOn [Inhabited (Cell n)] (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ}
    (batch : Fin m → Cell n) (N : ℕ) :
    firstRecs batch (T.B (ansOn (batchCells T batch) o)) N = firstRecs batch (T.B o) N := by
  funext j
  simp only [firstRecs, recs_ansOn]

theorem trainRecs_ansOn (T : Table n) (o : Fin n → Fin n → Bool) {m : ℕ}
    (batch : Fin m → Cell n) :
    trainRecs T (ansOn (batchCells T batch) o) batch = trainRecs T o batch := by
  unfold trainRecs
  by_cases hn : 0 < n
  · have : Inhabited (Cell n) := cellInh hn
    simp only [dite_eq_left hn, recs_ansOn, firstRecs_ansOn]
  · simp only [dite_eq_right hn]

theorem unflagged_ansOn (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    {N : ℕ} (e : Fin N → Cell n) :
    unflagged T (ansOn (flagCells T pilots e) o) pilots e = unflagged T o pilots e := by
  ext j
  rw [mem_unflagged, mem_unflagged]
  apply not_congr
  unfold Table.flagged
  constructor
  · rintro ⟨c, hc, hs, hp, hpos⟩
    rw [cellPos_ansOn, Bool.and_eq_true] at hpos
    exact ⟨c, hc, hs, hp, hpos.2⟩
  · rintro ⟨c, hc, hs, hp, hpos⟩
    refine ⟨c, hc, hs, hp, ?_⟩
    rw [cellPos_ansOn, Bool.and_eq_true]
    refine ⟨?_, hpos⟩
    rw [decide_eq_true_eq, flagCells, Finset.mem_filter]
    exact ⟨hc, hp, j, hs⟩

theorem headArcs_ansOn (T : Table n) (o : Fin n → Fin n → Bool) {N : ℕ} (U : Finset (Fin N))
    (e : Fin N → Cell n) :
    headArcs T (ansOn (headCells T U e) o) U e = headArcs T o U e := by
  ext ⟨j, l⟩
  rw [mem_headArcs, mem_headArcs]
  refine and_congr_right fun hj => and_congr_right fun hl => and_congr_right fun hjl => ?_
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun hh =>
    and_congr_right fun hs => ?_
  have hmem : c ∈ headCells T U e := by
    rw [headCells, Finset.mem_filter]
    exact ⟨hc, j, hj, l, hl, hjl, hh, hs⟩
  rw [cellPos_ansOn]
  simp [hmem]

/-! ### The simulation lemmas -/

section Simulation

variable (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool)

theorem E_askCells_bind {α : Type} (S : Finset (Cell n))
    (k : (Fin n → Fin n → Bool) → Alg (Fin n) α) (g : α → ℝ) :
    (askCells S >>= k).E o g = (k (ansOn S o)).E o g :=
  Alg.E_askSet_bind o _ k g

theorem card_cellPairs (S : Finset (Cell n)) : (cellPairs S).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem cost_askCells_bind {α : Type} (S : Finset (Cell n))
    (k : (Fin n → Fin n → Bool) → Alg (Fin n) α) :
    (askCells S >>= k).cost o = S.card + (k (ansOn S o)).cost o := by
  unfold askCells
  rw [Alg.cost_askSet_bind, card_cellPairs]
  rfl

theorem outs_askCells_bind {α : Type} (S : Finset (Cell n))
    (k : (Fin n → Fin n → Bool) → Alg (Fin n) α) :
    (askCells S >>= k).outs o = (k (ansOn S o)).outs o := by
  unfold askCells
  rw [Alg.outs_bind, Alg.outs_askSet]
  simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]
  rfl

/-- After the draws, the algorithm returns `trainFn` of the draws. -/
theorem trainRun_E (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D)
    (batch : Fin m → Cell n) (g : TrainOut n → ℝ) :
    (trainRun T m pilots refs batch).E o g = g (trainFn T m o pilots refs batch) := by
  unfold trainRun
  rw [E_askCells_bind, trainRecs_ansOn]
  unfold trainFn
  cases trainRecs T o batch with
  | none => rfl
  | some e =>
    simp only
    rw [E_askCells_bind, E_askCells_bind, unflagged_ansOn, headArcs_ansOn]
    rfl

/-- After the draws, the algorithm makes `trainComps` comparisons. -/
theorem trainRun_cost (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D)
    (batch : Fin m → Cell n) :
    (trainRun T m pilots refs batch).cost o = (trainComps T m o pilots batch : ℝ) := by
  unfold trainRun
  rw [cost_askCells_bind, trainRecs_ansOn]
  unfold trainComps
  cases trainRecs T o batch with
  | none => simp
  | some e =>
    simp only
    rw [cost_askCells_bind, cost_askCells_bind, unflagged_ansOn, Alg.cost_pure]
    push_cast
    ring

/-- After the draws, the only possible output is `trainFn` of the draws. -/
theorem trainRun_outs (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D)
    (batch : Fin m → Cell n) :
    (trainRun T m pilots refs batch).outs o = {trainFn T m o pilots refs batch} := by
  unfold trainRun
  rw [outs_askCells_bind, trainRecs_ansOn]
  unfold trainFn
  cases trainRecs T o batch with
  | none => rfl
  | some e =>
    simp only
    rw [outs_askCells_bind, outs_askCells_bind, unflagged_ansOn, headArcs_ansOn]
    rfl

theorem legal_askCells {adj : Fin n → Fin n → Prop} (h : ∀ c ∈ T.F, adj c.2 c.1)
    (S : Finset (Cell n)) (hS : S ⊆ T.F) : (askCells S).Legal adj := by
  unfold askCells
  rw [Alg.legal_askSet]
  intro p hp
  unfold cellPairs at hp
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
  exact h c (hS hc)

/-- After the draws, the algorithm only compares cells of the table. -/
theorem trainRun_legal {adj : Fin n → Fin n → Prop} (h : ∀ c ∈ T.F, adj c.2 c.1)
    (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n) :
    (trainRun T m pilots refs batch).Legal adj := by
  unfold trainRun
  refine Alg.legal_bind (legal_askCells T h _ (Finset.filter_subset _ _)) fun a1 => ?_
  cases trainRecs T a1 batch with
  | none => exact Alg.legal_pure _ _
  | some e =>
    simp only
    refine Alg.legal_bind (legal_askCells T h _ (Finset.filter_subset _ _)) fun a2 => ?_
    refine Alg.legal_bind (legal_askCells T h _ (Finset.filter_subset _ _)) fun a3 => ?_
    exact Alg.legal_pure _ _

/-- The algorithm on an empty table. -/
theorem train_of_empty (hF : ¬ T.F.Nonempty) :
    train T m = pure (incompleteOut fun _ => false) := by
  unfold train
  rw [dite_eq_right hF]

/-- **Simulation, nested form.**  The expectation of a function of the output of `train` is the
expectation over the pilots, the references and the batch of the function of `trainFn`. -/
theorem train_E (hF : T.F.Nonempty) (g : TrainOut n → ℝ) :
    (train T m).E o g =
      (pilotsDist T).E fun pilots => (refsDist T).E fun refs => (batchDist T hF m).E fun batch =>
        g (trainFn T m o pilots refs batch) := by
  unfold train
  rw [dite_eq_left hF]
  simp only [Alg.E_sample_bind, pilotsND_toDist, refsND_toDist, batchND_toDist, trainRun_E]

/-- The joint distribution of the three draws: pilots, references, batch. -/
def drawsDist (hF : T.F.Nonempty) :
    Dist ((Copy n → Bool) × (Copy n → Fin b0 → Fin T.D) × (Fin m → Cell n)) :=
  (pilotsDist T).prod ((refsDist T).prod (batchDist T hF m))

/-- **Simulation, product form.** -/
theorem train_E_prod (hF : T.F.Nonempty) (g : TrainOut n → ℝ) :
    (train T m).E o g =
      (drawsDist T m hF).E fun ω => g (trainFn T m o ω.1 ω.2.1 ω.2.2) := by
  rw [train_E T m o hF, drawsDist, Dist.prod_E]
  simp only [Dist.prod_E]

/-- **The cost of training**: the expected number of compared cells, over the pilots and the
batch. -/
theorem train_cost_eq (hF : T.F.Nonempty) :
    (train T m).cost o =
      (pilotsDist T).E fun pilots => (batchDist T hF m).E fun batch =>
        (trainComps T m o pilots batch : ℝ) := by
  unfold train
  rw [dite_eq_left hF]
  simp only [Alg.cost_sample_bind, pilotsND_toDist, refsND_toDist, batchND_toDist, trainRun_cost,
    Dist.E_const]

/-- Every output of `train` is `trainFn` of some draws, with a batch of cells of the table. -/
theorem train_outs (hF : T.F.Nonempty) {out : TrainOut n} (h : out ∈ (train T m).outs o) :
    ∃ (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n),
      (∀ i, batch i ∈ T.F) ∧ out = trainFn T m o pilots refs batch := by
  classical
  unfold train at h
  rw [dite_eq_left hF] at h
  obtain ⟨pilots, _, h⟩ := (Alg.mem_outs_bind o).mp h
  obtain ⟨refs, _, h⟩ := (Alg.mem_outs_bind o).mp h
  obtain ⟨batch, hb, h⟩ := (Alg.mem_outs_bind o).mp h
  rw [trainRun_outs] at h
  refine ⟨pilots, refs, batch, fun i => ?_, h⟩
  rw [Alg.outs_sample] at hb
  have hw : 0 < ∏ j, (NDist.uniformOn T.F hF).w (batch j) := hb
  by_contra hi
  have h0 : (NDist.uniformOn T.F hF).w (batch i) = 0 := by
    simp [NDist.uniformOn, hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at hw
  exact lt_irrefl _ hw

end Simulation

/-- **Training only compares cells of the table** (the field `legal` of `TrainSpec`). -/
theorem train_legal : ∀ (T : Table n) (m : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ c ∈ T.F, adj c.2 c.1) → (train T m).Legal adj := by
  intro T m adj h
  unfold train
  by_cases hF : T.F.Nonempty
  · rw [dite_eq_left hF]
    refine Alg.legal_sample_bind _ fun pilots => ?_
    refine Alg.legal_sample_bind _ fun refs => ?_
    refine Alg.legal_sample_bind _ fun batch => ?_
    exact trainRun_legal T m h pilots refs batch
  · rw [dite_eq_right hF]
    exact Alg.legal_pure _ _

end GenSort
