import GenSort.Learner.Train.Basic

/-!
# Lemma 5.1 (coverage), deterministic part

For positive records `e` and the retained list `ret = retOf T (ord π) pilots e`, every record `j`
whose star is not flagged and whose head is not marked has at most `k` slots of its star holding
a left copy that does not rank strictly below its head (`Miss.coverage`).

The proof follows the paper: such a record is scanned and not retained; its head lies in no star
retained before it (a positive cell there would mark the head, a negative one would be an arc
`j → r` and put `j` before `r` in the scan); hence its head ranks strictly above every left copy
covered when `j` is scanned, and fewer than `k + 1` heads of its star are not covered.
-/

namespace GenSort

namespace Miss

variable {n : ℕ}

/-! ### The scan of a concatenation, and the covered set -/

section Scan

variable (T : Table n) (k : ℕ) {N : ℕ} (e : Fin N → Cell n)

theorem scanList_append (l₁ l₂ : List (Fin N)) (Y : Finset (Copy n)) :
    scanList T k e (l₁ ++ l₂) Y
      = scanList T k e l₁ Y ++ scanList T k e l₂ (scanCov T k e l₁ Y) := by
  induction l₁ generalizing Y with
  | nil => rfl
  | cons j l ih =>
    rw [List.cons_append, scanList_cons, scanList_cons, scanCov_cons]
    split_ifs
    · rw [ih, List.cons_append]
    · rw [ih]

/-- The covered set consists of the initial set and of the heads of the retained stars. -/
theorem mem_scanCov (l : List (Fin N)) (Y : Finset (Copy n)) (z : Copy n) :
    z ∈ scanCov T k e l Y ↔ z ∈ Y ∨ ∃ r ∈ scanList T k e l Y, z ∈ T.N (T.star (e r)) := by
  induction l generalizing Y with
  | nil => simp [scanList_nil, scanCov_nil]
  | cons j l ih =>
    rw [scanList_cons, scanCov_cons]
    split_ifs
    · rw [ih, Finset.mem_union]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    · rw [ih]

end Scan

/-! ### The head tests are acyclic -/

/-- The arcs of the head tests between positive records increase the position of the star of the
record in the hidden order (Figure 2). -/
theorem arcs_rankInc (T : Table n) (π : Equiv.Perm (Fin n)) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) (he : ∀ j, e j ∈ T.B (ord π)) :
    RankInc (fun j => (π (T.star (e j)).1).val) (arcs T (ord π) pilots e) := by
  rintro ⟨j, l⟩ ha
  rw [arcs, mem_headArcs] at ha
  obtain ⟨_, _, _, c, hc, hh, hs, hneg⟩ := ha
  obtain ⟨hjF, hjpos⟩ := (T.mem_B _ _).mp (he j)
  have h1 : π (e j).2 < π (e j).1 := by
    simpa [cellPos] using hjpos
  have h2 : π c.1 ≤ π c.2 := by
    simpa [cellPos, ord] using hneg
  have h3 : π c.1 ≠ π c.2 := fun h => T.ne c hc (π.injective h)
  have hc1 : c.1 = (e j).1 := by rw [← T.head_fst c hc, hh, T.head_fst _ hjF]
  have hc2 : (T.star (e l)).1 = c.2 := by rw [← hs, T.star_fst c hc]
  have hj2 : (T.star (e j)).1 = (e j).2 := T.star_fst _ hjF
  show (π (T.star (e j)).1).val < (π (T.star (e l)).1).val
  rw [hj2, hc2]
  have h4 : π c.1 < π c.2 := lt_of_le_of_ne h2 h3
  rw [hc1] at h4
  exact lt_trans h1 h4

/-! ### The slots that can prevent a flip -/

/-- The slots of the star `v` whose content does not rank strictly below the left copy `x`: a
reference of `v` prevents the flip of the cell of `x` at `v` iff it falls on one of them. -/
noncomputable def badSlots (T : Table n) (ret : List (Copy n)) (x v : Copy n) : Finset (Fin T.D) :=
  Finset.univ.filter fun s => ¬ aboveSlot T ret x (T.slot v s)

theorem mem_badSlots (T : Table n) (ret : List (Copy n)) (x v : Copy n) (s : Fin T.D) :
    s ∈ badSlots T ret x v ↔ ¬ aboveSlot T ret x (T.slot v s) := by
  simp [badSlots]

/-- A slot is bad iff it holds a left copy `z` such that `x` does not rank strictly above `z`. -/
theorem mem_badSlots_iff (T : Table n) (ret : List (Copy n)) (x v : Copy n) (s : Fin T.D) :
    s ∈ badSlots T ret x v ↔ ∃ z, T.slot v s = some z ∧ ¬ rankAbove T ret x z := by
  rw [mem_badSlots]
  cases h : T.slot v s with
  | none => simp
  | some z => simp

/-- **Lemma 5.1, deterministic part.**  Let all records be positive.  A record whose star is not
flagged and whose head is not marked has at most `k` bad slots at its star. -/
theorem coverage (T : Table n) (π : Equiv.Perm (Fin n)) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) (he : ∀ j, e j ∈ T.B (ord π)) (j : Fin N)
    (hf : ¬ T.flagged (ord π) pilots (T.star (e j)))
    (hm : ¬ T.marked (ord π) (retOf T (ord π) pilots e) (T.head (e j))) :
    (badSlots T (retOf T (ord π) pilots e) (T.head (e j)) (T.star (e j))).card ≤ kOf T.D := by
  classical
  set o := ord π with ho
  set U := unflagged T o pilots e with hU
  set A := arcs T o pilots e with hA
  set L := scanOrder A U with hLdef
  have hjU : j ∈ U := (mem_unflagged T o pilots e j).mpr hf
  have hjL : j ∈ L := (mem_scanOrder A U j).mpr hjU
  have hLnd : L.Nodup := scanOrder_nodup A U
  have hLpw : L.Pairwise (scanLE (depth A)) := scanOrder_pairwise A U
  have hret : retOf T o pilots e = (scanList T (kOf T.D) e L ∅).map fun i => T.star (e i) := rfl
  obtain ⟨hjF, hjpos⟩ := (T.mem_B _ _).mp (he j)
  -- a retained record has a marked head, so `j` is not retained
  have hjnr : j ∉ scanList T (kOf T.D) e L ∅ := by
    intro hjr
    refine hm ⟨e j, hjF, rfl, ?_, hjpos⟩
    rw [hret]
    exact List.mem_map.mpr ⟨j, hjr, rfl⟩
  -- split the scan at `j`
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem hjL
  have hsplit := scanList_append T (kOf T.D) e L1 (j :: L2) ∅
  rw [← hL] at hsplit
  set Yj := scanCov T (kOf T.D) e L1 ∅ with hYj
  have hnot : ¬ kOf T.D < (T.N (T.star (e j)) \ Yj).card := by
    intro hlt
    apply hjnr
    rw [hsplit, scanList_cons, ite_eq_left hlt]
    exact List.mem_append_right _ List.mem_cons_self
  have hsplit' : scanList T (kOf T.D) e L ∅
      = scanList T (kOf T.D) e L1 ∅ ++ scanList T (kOf T.D) e L2 Yj := by
    rw [hsplit, scanList_cons, ite_eq_right hnot]
  rw [hL] at hLnd hLpw
  -- the head of `j` lies in no star retained before `j`
  have hx : ∀ r ∈ scanList T (kOf T.D) e L1 ∅, T.head (e j) ∉ T.N (T.star (e r)) := by
    intro r hr hmem
    have hrL1 : r ∈ L1 := mem_of_mem_scanList T (kOf T.D) e hr
    have hrL : r ∈ L := by
      rw [hL]
      exact List.mem_append_left _ hrL1
    have hrU : r ∈ U := (mem_scanOrder A U r).mp hrL
    have hjr : j ≠ r := by
      rintro rfl
      exact (List.disjoint_of_nodup_append hLnd) hrL1 List.mem_cons_self
    obtain ⟨c, hc, hcs, hch⟩ := (T.mem_N _ _).mp hmem
    cases hpos : cellPos o c with
    | true =>
      refine hm ⟨c, hc, hch, ?_, hpos⟩
      rw [hret, hsplit', hcs]
      exact List.mem_map.mpr ⟨r, List.mem_append_left _ hr, rfl⟩
    | false =>
      have harc : (j, r) ∈ A :=
        (mem_headArcs T o U e j r).mpr ⟨hjU, hrU, hjr, c, hc, hch, hcs, hpos⟩
      have hdep : depth A r < depth A j :=
        depth_lt_of_arc (arcs_rankInc T π pilots e he) harc
      have hrj : scanLE (depth A) r j :=
        (List.pairwise_append.mp hLpw).2.2 r hrL1 j List.mem_cons_self
      rcases hrj with h | ⟨h, _⟩ <;> omega
  -- every bad slot holds a head of the star of `j` that was not covered
  have hbad : ∀ s ∈ badSlots T (retOf T o pilots e) (T.head (e j)) (T.star (e j)),
      ∃ z, T.slot (T.star (e j)) s = some z ∧ z ∈ T.N (T.star (e j)) \ Yj := by
    intro s hs
    obtain ⟨z, hz, hrank⟩ := (mem_badSlots_iff T _ _ _ s).mp hs
    refine ⟨z, hz, Finset.mem_sdiff.mpr ⟨T.slot_mem hz, fun hzY => hrank ?_⟩⟩
    rcases (mem_scanCov T (kOf T.D) e L1 ∅ z).mp hzY with h | ⟨r, hr, hzr⟩
    · exact absurd h (Finset.notMem_empty z)
    · rw [hret, hsplit', List.map_append]
      refine rankAbove_append_of_prefix T _ _ (fun v hv => ?_)
        ⟨T.star (e r), List.mem_map.mpr ⟨r, hr, rfl⟩, hzr⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hv
      exact hx r' hr'
  calc (badSlots T (retOf T o pilots e) (T.head (e j)) (T.star (e j))).card
      ≤ (T.N (T.star (e j)) \ Yj).card := by
        refine Finset.card_le_card_of_injOn
          (fun s => (T.slot (T.star (e j)) s).getD (T.head (e j))) ?_ ?_
        · intro s hs
          obtain ⟨z, hz, hzm⟩ := hbad s hs
          simpa [hz] using hzm
        · intro s hs s' hs' hss
          obtain ⟨z, hz, _⟩ := hbad s hs
          obtain ⟨z', hz', _⟩ := hbad s' hs'
          simp only [hz, hz', Option.getD_some] at hss
          rw [hss] at hz
          exact T.slot_inj hz hz'
    _ ≤ kOf T.D := not_lt.mp hnot

end Miss

end GenSort
