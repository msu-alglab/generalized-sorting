import GenSort.Learner.Train.MissDist
import GenSort.Learner.Train.MissScan
import GenSort.Learner.Train.MissTrace
import GenSort.Learner.Train.MissNum
import GenSort.Tools.Chernoff

/-!
# Lemma 5.1 (coverage) and Lemma 5.2 (generalization): the field `miss` of `TrainSpec`

`train_miss`: in a complete class the ideal correction misses at most `|B| / 12` positive cells
in expectation.

The proof follows Section 5 of the paper.

* Reduction (`train_miss`): by `train_E` and `first_records_uniform` it suffices to bound, for
  fixed pilots, the expectation over the references and over `N` independent uniform positive
  records `e` of `|B ∖ C*(e)|` (`Miss.miss_refs_records`).
* Lemma 5.1 (`Miss.refs_P_record_le`): for fixed positive records, over the references, every
  record is outside `C*` with probability at most `b₀ k / D ≤ 1/72`.  The deterministic part is
  `Miss.coverage` in `MissScan.lean`.
* Lemma 5.2: for fixed pilots and references, the bad event `Miss.Bad` is that for some set `I`
  of at most `q` records and some ordering of `I` the candidate rule misses a fraction of `B`
  larger than `ξ = 1/36` plus the fraction of the records outside `I` that it misses.  It has
  probability at most `δ ≤ 1/36` (`Miss.bad_P_le`, by `Miss.cond_deviation`,
  `Miss.card_traces_le` and a union bound; `Miss.delta_le`).  Outside the bad event
  `|B ∖ C*| / |B| ≤ ξ + 2 μ̂` for the fraction `μ̂` of the records that `C*` misses
  (`Miss.miss_pointwise`).
* Total: `1/36 + 2/72 + 1/36 = 1/12`.
-/

noncomputable section

namespace GenSort

namespace Miss

variable {n : ℕ}

/-- An affine pointwise bound gives the same bound for the expectations. -/
theorem E_affine_le {Ω : Type} [Fintype Ω] (d : Dist Ω) (f g h : Ω → ℝ) (a b c : ℝ)
    (hle : ∀ x, 0 < d.w x → f x ≤ a + b * g x + c * h x) :
    d.E f ≤ a + b * d.E g + c * d.E h :=
  calc d.E f ≤ d.E (fun x => a + b * g x + c * h x) := d.E_mono hle
    _ = a + b * d.E g + c * d.E h := by
        rw [Dist.E_add, Dist.E_add, Dist.E_const, Dist.E_const_mul, Dist.E_const_mul]

/-! ### Lemma 5.1, probabilistic part -/

/-- A fixed reference of a fixed star falls into a set `S` of slots with probability `|S| / D`. -/
theorem refs_P_mem (T : Table n) (v : Copy n) (r : Fin b0) (S : Finset (Fin T.D)) :
    (refsDist T).P (fun refs => refs v r ∈ S) = (S.card : ℝ) / T.D := by
  rw [Dist.P_eq_E_ite]
  unfold refsDist
  refine (Dist.pi_E_eval (fun _ : Copy n => Dist.pi fun _ : Fin b0 => slotDist T) v
    (fun ρ : Fin b0 → Fin T.D => if ρ r ∈ S then (1 : ℝ) else 0)).trans ?_
  refine (Dist.pi_E_eval (fun _ : Fin b0 => slotDist T) r
    (fun s : Fin T.D => if s ∈ S then (1 : ℝ) else 0)).trans ?_
  rw [← Dist.P_eq_E_ite]
  refine (Dist.uniformOn_P _ _ _).trans ?_
  simp

/-- Over the references, a cell of the table is outside the candidate rule of a fixed list `ret`
with probability at most `b₀ / D` times the number of bad slots of its star for its head. -/
theorem refs_P_notMem_le (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (ret : List (Copy n)) (c : Cell n) (hc : c ∈ T.F) :
    (refsDist T).P (fun refs => c ∉ candRule T o pilots refs ret)
      ≤ b0 * ((badSlots T ret (T.head c) (T.star c)).card : ℝ) / T.D := by
  calc (refsDist T).P (fun refs => c ∉ candRule T o pilots refs ret)
      ≤ (refsDist T).P (fun refs => ∃ r ∈ (Finset.univ : Finset (Fin b0)),
          refs (T.star c) r ∈ badSlots T ret (T.head c) (T.star c)) := by
        refine Dist.P_mono _ fun refs _ h => ?_
        by_contra hcon
        apply h
        rw [mem_candRule]
        refine ⟨hc, Or.inr (Or.inr ((mem_rankFlipOf T ret refs c).mpr ⟨hc, fun r => ?_⟩))⟩
        by_contra hr
        exact hcon ⟨r, Finset.mem_univ r, (mem_badSlots T ret _ _ _).mpr hr⟩
    _ ≤ ∑ r ∈ (Finset.univ : Finset (Fin b0)), (refsDist T).P (fun refs =>
          refs (T.star c) r ∈ badSlots T ret (T.head c) (T.star c)) :=
        Dist.P_exists_le _ _ _
    _ = b0 * ((badSlots T ret (T.head c) (T.star c)).card : ℝ) / T.D := by
        simp only [refs_P_mem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lemma 5.1.**  For positive records, over the references, every record is outside the ideal
correction with probability at most `b₀ k / D ≤ b₀ τ = 1/72`. -/
theorem refs_P_record_le (T : Table n) (π : Equiv.Perm (Fin n)) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) (he : ∀ j, e j ∈ T.B (ord π)) (j : Fin N) :
    (refsDist T).P (fun refs =>
        e j ∉ candRule T (ord π) pilots refs (retOf T (ord π) pilots e)) ≤ 1 / 72 := by
  have hjF : e j ∈ T.F := ((T.mem_B _ _).mp (he j)).1
  by_cases hfm : T.flagged (ord π) pilots (T.star (e j)) ∨
      T.marked (ord π) (retOf T (ord π) pilots e) (T.head (e j))
  · rw [P_eq_zero]
    · norm_num
    · intro refs h
      apply h
      rw [mem_candRule]
      exact ⟨hjF, hfm.elim Or.inl fun h => Or.inr (Or.inl h)⟩
  · rw [not_or] at hfm
    have hcov := coverage T π pilots e he j hfm.1 hfm.2
    refine (refs_P_notMem_le T _ pilots _ (e j) hjF).trans ?_
    have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
    have hk : kOf T.D * tauInv ≤ T.D := Nat.div_mul_le_self _ _
    have hk' : (kOf T.D : ℝ) * 10296 ≤ T.D := by
      have h : ((kOf T.D * tauInv : ℕ) : ℝ) ≤ T.D := by exact_mod_cast hk
      simpa [tauInv, b0] using h
    have hcov' : ((badSlots T (retOf T (ord π) pilots e) (T.head (e j)) (T.star (e j))).card : ℝ)
        ≤ kOf T.D := by exact_mod_cast hcov
    have hb0 : (b0 : ℝ) = 143 := by norm_num [b0]
    rw [div_le_iff₀ hD, hb0]
    linarith

/-! ### Lemma 5.2: the bad event -/

/-- The bad event of Lemma 5.2 for the records `e`: for some set `I` of at most `q` records, some
candidate rule `C` of `I` misses a fraction of the positive cells that exceeds `ξ = 1/36` plus
the fraction of the records outside `I` that `C` misses. -/
def Bad (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (hB : (T.B o).Nonempty) (q : ℕ) {N : ℕ}
    (e : Fin N → Cell n) : Prop :=
  ∃ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.card ≤ q),
    ∃ C ∈ candFam T o pilots refs I e,
      (Dist.uniformOn (T.B o) hB).P (fun x => x ∉ C)
        > ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + 1 / 36

open Classical in
/-- The indicator of the bad event. -/
def badInd (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (hB : (T.B o).Nonempty) (q : ℕ) {N : ℕ}
    (e : Fin N → Cell n) : ℝ :=
  if Bad T o pilots refs hB q e then 1 else 0

theorem E_badInd (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (hB : (T.B o).Nonempty) (q : ℕ) {N : ℕ}
    (d : Dist (Fin N → Cell n)) :
    d.E (fun e => badInd T o pilots refs hB q e) = d.P (fun e => Bad T o pilots refs hB q e) :=
  rfl

/-- **The bad event is unlikely** (traces, deviation and the union bound over the sets `I`). -/
theorem bad_P_le (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (hB : (T.B o).Nonempty) (q N : ℕ) (hq : 1 ≤ q)
    (hN : q + 2592 ≤ N) :
    ((Dist.uniformOn (T.B o) hB).iid N).P (fun e => Bad T o pilots refs hB q e)
      ≤ (Real.exp 1 * N / q) ^ q *
          (2 * (Real.exp 1 * ((2 * b0 * N : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (q + 1) *
            Real.exp (-(((N - q : ℕ) : ℝ) * (1 / 36 : ℝ) ^ 2) / 8)) := by
  classical
  unfold Bad
  set d := Dist.uniformOn (T.B o) hB with hd
  set Btr : ℝ := (Real.exp 1 * ((2 * b0 * N : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (q + 1) with hBtr
  have hBtr0 : 0 ≤ Btr := by positivity
  set ε : ℝ := 2 * Btr * Real.exp (-(((N - q : ℕ) : ℝ) * (1 / 36 : ℝ) ^ 2) / 8) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hb0N : N ≤ 2 * b0 * N := by
    have h : 1 ≤ 2 * b0 := by norm_num [b0]
    nlinarith
  -- one set `I`: conditioning on the records at `I`, Lemma 2.4 and the trace bound
  have hI : ∀ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.card ≤ q),
      (d.iid N).P (fun e => ∃ C ∈ candFam T o pilots refs I e,
        d.P (fun x => x ∉ C)
          > ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + 1 / 36) ≤ ε := by
    intro I hI
    have hIq : I.card ≤ q := (Finset.mem_filter.mp hI).2
    refine (cond_deviation d I (fun e => candFam T o pilots refs I e)
      (candFam_congr T o pilots refs I) (1 / 36) (by norm_num) (by norm_num) ?_ Btr ?_).trans ?_
    · have h : (2592 : ℝ) ≤ ((N - I.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2592 ≤ N - I.card by omega)
      have h2 : ((1 : ℝ) / 36) ^ 2 = 1 / 1296 := by norm_num
      rw [h2]
      linarith
    · intro e S hS
      have h1 := card_traces_le T o pilots refs I e S
      have hSb : S.card * b0 ≤ 2 * b0 * N :=
        calc S.card * b0 ≤ (2 * N) * b0 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * b0 * N := by ring
      have h2 : ∑ j ∈ Finset.range (I.card + 1 + 1), (S.card * b0).choose j
          ≤ ∑ j ∈ Finset.range (q + 1 + 1), (2 * b0 * N).choose j :=
        calc ∑ j ∈ Finset.range (I.card + 1 + 1), (S.card * b0).choose j
            ≤ ∑ j ∈ Finset.range (I.card + 1 + 1), (2 * b0 * N).choose j :=
              Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hSb
          _ ≤ ∑ j ∈ Finset.range (q + 1 + 1), (2 * b0 * N).choose j :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h3 := sum_choose_le (2 * b0 * N) (q + 1) (by omega) (le_trans (by omega) hb0N)
      calc ((((candFam T o pilots refs I e).image fun C => C ∩ S).card : ℕ) : ℝ)
          ≤ ((∑ j ∈ Finset.range (q + 1 + 1), (2 * b0 * N).choose j : ℕ) : ℝ) := by
            exact_mod_cast h1.trans h2
        _ = ∑ j ∈ Finset.range (q + 1 + 1), ((2 * b0 * N).choose j : ℝ) := by
            push_cast
            rfl
        _ ≤ Btr := h3
    · have hM : ((N - q : ℕ) : ℝ) ≤ ((N - I.card : ℕ) : ℝ) := by
        exact_mod_cast (show N - q ≤ N - I.card by omega)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ (1 / 36) ^ 2)
      linarith
  -- the number of sets `I`
  have hcard : ((((Finset.univ : Finset (Fin N)).powerset.filter
      (fun I => I.card ≤ q)).card : ℕ) : ℝ) ≤ (Real.exp 1 * N / q) ^ q := by
    rw [card_filter_powerset_card_le (Finset.univ : Finset (Fin N)) q, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    exact sum_choose_le N q hq (by omega)
  calc (d.iid N).P (fun e => ∃ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter
          (fun I => I.card ≤ q), ∃ C ∈ candFam T o pilots refs I e,
        d.P (fun x => x ∉ C)
          > ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + 1 / 36)
      ≤ ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.card ≤ q),
          (d.iid N).P (fun e => ∃ C ∈ candFam T o pilots refs I e,
            d.P (fun x => x ∉ C)
              > ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + 1 / 36) :=
        Dist.P_exists_le _ _ _
    _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.card ≤ q), ε :=
        Finset.sum_le_sum hI
    _ = ((((Finset.univ : Finset (Fin N)).powerset.filter
          (fun I => I.card ≤ q)).card : ℕ) : ℝ) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp 1 * N / q) ^ q * ε := mul_le_mul_of_nonneg_right hcard hε0

/-! ### Lemma 5.2: outside the bad event -/

/-- The number of records outside the ideal correction, as a sum of indicators. -/
def missCount (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) {N : ℕ} (e : Fin N → Cell n) : ℝ :=
  ∑ j : Fin N, if e j ∉ candRule T o pilots refs (retOf T o pilots e) then 1 else 0

theorem retIdx_nodup (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) {N : ℕ}
    (e : Fin N → Cell n) : (retIdx T o pilots e).Nodup :=
  (scanList_sublist T (kOf T.D) e _ ∅).nodup (scanOrder_nodup _ _)

theorem retIdx_length_le (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    {N : ℕ} (e : Fin N → Cell n) : (retIdx T o pilots e).length ≤ qOf n T.D := by
  have h := (trainOut_spec T o pilots (fun _ _ => ⟨0, T.D_pos⟩) e).1
  simpa [trainOut, retOf] using h

/-- **The pointwise bound of Lemma 5.2.**  Outside the bad event, the ideal correction misses a
fraction of the positive cells at most `ξ` plus twice the fraction of the records that it
misses; in any case it misses at most all of them. -/
theorem miss_pointwise (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (hB : (T.B o).Nonempty) {N : ℕ} (hN : 0 < N)
    (hqN : 2 * qOf n T.D ≤ N) (e : Fin N → Cell n) :
    (((T.B o) \ candRule T o pilots refs (retOf T o pilots e)).card : ℝ)
      ≤ (T.B o).card / 36 + 2 * (T.B o).card / N * missCount T o pilots refs e
        + (T.B o).card * badInd T o pilots refs hB (qOf n T.D) e := by
  classical
  set C := candRule T o pilots refs (retOf T o pilots e) with hC
  have hBpos : (0 : ℝ) < (T.B o).card := by exact_mod_cast hB.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : (((T.B o) \ C).card : ℝ) ≤ (T.B o).card := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hmiss0 : 0 ≤ missCount T o pilots refs e :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hterm0 : 0 ≤ 2 * (T.B o).card / N * missCount T o pilots refs e := by positivity
  by_cases hbad : Bad T o pilots refs hB (qOf n T.D) e
  · have h36 : (0 : ℝ) ≤ (T.B o).card / 36 := by positivity
    have hind : badInd T o pilots refs hB (qOf n T.D) e = 1 := by
      unfold badInd
      exact ite_eq_left hbad
    rw [hind]
    linarith
  · have hind : badInd T o pilots refs hB (qOf n T.D) e = 0 := by
      unfold badInd
      exact ite_eq_right hbad
    rw [hind, mul_zero, add_zero]
    have hσnd := retIdx_nodup T o pilots e
    have hσlen := retIdx_length_le T o pilots e
    set I := (retIdx T o pilots e).toFinset with hI
    have hIcard : I.card ≤ qOf n T.D := by
      rw [hI, List.toFinset_card_of_nodup hσnd]
      exact hσlen
    have hImem : I ∈ (Finset.univ : Finset (Fin N)).powerset.filter
        (fun I => I.card ≤ qOf n T.D) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hIcard⟩
    have hCfam : C ∈ candFam T o pilots refs I e :=
      (mem_candFam T o pilots refs I e C).mpr ⟨retIdx T o pilots e, hσnd, rfl, rfl⟩
    have h : ¬ ((Dist.uniformOn (T.B o) hB).P (fun x => x ∉ C)
        > ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + 1 / 36) :=
      fun h => hbad ⟨I, hImem, C, hCfam, h⟩
    rw [not_lt] at h
    have hP : (Dist.uniformOn (T.B o) hB).P (fun x => x ∉ C)
        = (((T.B o) \ C).card : ℝ) / (T.B o).card := by
      have hfil : (T.B o).filter (fun x => x ∉ C) = (T.B o) \ C := by
        ext x
        simp [Finset.mem_sdiff]
      rw [Dist.uniformOn_P, hfil]
    have hcnt : ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) ≤ missCount T o pilots refs e := by
      have h1 : {k : Fin N | k ∉ I ∧ e k ∉ C}
          ⊆ ((Finset.univ.filter fun k => e k ∉ C : Finset (Fin N)) : Set (Fin N)) := by
        intro k hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and]
        exact hk.2
      have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h2
      unfold missCount
      rw [Finset.sum_boole]
      exact_mod_cast h2
    have hM : (N : ℝ) / 2 ≤ ((N - I.card : ℕ) : ℝ) := by
      have h1 : N ≤ 2 * (N - I.card) := by omega
      have h2 : (N : ℝ) ≤ 2 * ((N - I.card : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hMpos : (0 : ℝ) < ((N - I.card : ℕ) : ℝ) := by linarith [half_pos hNpos]
    have hcnt0 : (0 : ℝ) ≤ ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) := Nat.cast_nonneg _
    have hfrac : ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ)
        ≤ 2 * missCount T o pilots refs e / N := by
      rw [div_le_div_iff₀ hMpos hNpos]
      nlinarith
    rw [hP, div_le_iff₀ hBpos] at h
    calc (((T.B o) \ C).card : ℝ)
        ≤ (({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + 1 / 36)
            * (T.B o).card := h
      _ ≤ (2 * missCount T o pilots refs e / N + 1 / 36) * (T.B o).card :=
          mul_le_mul_of_nonneg_right (by linarith) hBpos.le
      _ = (T.B o).card / 36 + 2 * (T.B o).card / N * missCount T o pilots refs e := by
          field_simp
          ring

/-! ### Lemma 5.2: the expectation -/

theorem one_le_qOf {D : ℕ} (hD0 : 0 < D) (hDn : D ≤ n) : 1 ≤ qOf n D := by
  unfold qOf
  rw [Nat.le_div_iff_mul_le (by omega : 0 < kOf D + 1)]
  have h : kOf D ≤ D := Nat.div_le_self _ _
  omega

/-- **Lemmas 5.1 and 5.2 for fixed pilots**: over the references and over `N = C₀ (q + 1)`
independent uniform positive records, the ideal correction misses at most `|B| / 12` positive
cells in expectation.  (`N` is a variable here so that nothing unfolds the number `C₀`.) -/
theorem miss_refs_records (T : Table n) (π : Equiv.Perm (Fin n)) (pilots : Copy n → Bool)
    (hB : (T.B (ord π)).Nonempty) (hDn : T.D ≤ n) (N : ℕ) (hNq : N = C0 * (qOf n T.D + 1)) :
    (refsDist T).E (fun refs =>
        ((Dist.uniformOn (T.B (ord π)) hB).iid N).E (fun e =>
          (((T.B (ord π)) \ candRule T (ord π) pilots refs
            (retOf T (ord π) pilots e)).card : ℝ)))
      ≤ (T.B (ord π)).card / 12 := by
  set o := ord π with ho
  set q := qOf n T.D with hq
  set d := Dist.uniformOn (T.B o) hB with hd
  have hq1 : 1 ≤ q := one_le_qOf T.D_pos hDn
  have hC0 : C0 = 524288 := by norm_num [C0]
  have hN1 : q + 2592 ≤ N := by
    rw [hNq, hC0]
    omega
  have hN0 : 0 < N := by omega
  have h2q : 2 * q ≤ N := by
    rw [hNq, hC0]
    omega
  have hBpos : (0 : ℝ) < (T.B o).card := by exact_mod_cast hB.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  -- the failure probability
  set δ : ℝ := (Real.exp 1 * N / q) ^ q *
    (2 * (Real.exp 1 * ((2 * b0 * N : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (q + 1) *
      Real.exp (-(((N - q : ℕ) : ℝ) * (1 / 36 : ℝ) ^ 2) / 8)) with hδ
  have hδ36 : δ ≤ 1 / 36 := by
    have h := delta_le q hq1 (N : ℝ) (by rw [hNq]; push_cast; ring)
    have e1 : ((2 * b0 * N : ℕ) : ℝ) = 2 * (b0 : ℝ) * N := by push_cast; ring
    have e2 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    have e3 : ((N - q : ℕ) : ℝ) = (N : ℝ) - q := Nat.cast_sub (by omega)
    rw [hδ, e1, e2, e3]
    exact h
  -- for fixed references: the pointwise bound and the bad event
  have h1 : ∀ refs, (d.iid N).E (fun e =>
        (((T.B o) \ candRule T o pilots refs (retOf T o pilots e)).card : ℝ))
      ≤ (T.B o).card / 36
        + 2 * (T.B o).card / N * (d.iid N).E (fun e => missCount T o pilots refs e)
        + (T.B o).card * δ := by
    intro refs
    have h := E_affine_le (d.iid N) _ (fun e => missCount T o pilots refs e)
      (fun e => badInd T o pilots refs hB q e) _ _ _
      (fun e _ => miss_pointwise T o pilots refs hB hN0 h2q e)
    refine h.trans ?_
    have hP : (d.iid N).E (fun e => badInd T o pilots refs hB q e) ≤ δ := by
      rw [E_badInd]
      exact bad_P_le T o pilots refs hB q N hq1 hN1
    have h' := mul_le_mul_of_nonneg_left hP hBpos.le
    linarith
  -- the expected number of missed records, by Lemma 5.1
  have h3 : (refsDist T).E (fun refs => (d.iid N).E (fun e => missCount T o pilots refs e))
      ≤ N / 72 := by
    rw [Dist.E_E_comm]
    refine Dist.E_le_of_forall_le _ fun e he => ?_
    have hepos : ∀ j, e j ∈ T.B o := iid_uniformOn_mem hB he
    unfold missCount
    rw [Dist.E_sum]
    calc ∑ j : Fin N, (refsDist T).E (fun refs =>
            if e j ∉ candRule T o pilots refs (retOf T o pilots e) then (1 : ℝ) else 0)
        ≤ ∑ _j : Fin N, (1 / 72 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Dist.P_eq_E_ite]
          exact refs_P_record_le T π pilots e hepos j
      _ = N / 72 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcoef : (0 : ℝ) ≤ 2 * (T.B o).card / N := by positivity
  calc (refsDist T).E (fun refs => (d.iid N).E (fun e =>
          (((T.B o) \ candRule T o pilots refs (retOf T o pilots e)).card : ℝ)))
      ≤ (refsDist T).E (fun refs => ((T.B o).card / 36 + (T.B o).card * δ)
          + 2 * (T.B o).card / N * (d.iid N).E (fun e => missCount T o pilots refs e)) :=
        Dist.E_mono' _ fun refs => by linarith [h1 refs]
    _ = ((T.B o).card / 36 + (T.B o).card * δ) + 2 * (T.B o).card / N *
          (refsDist T).E (fun refs => (d.iid N).E (fun e => missCount T o pilots refs e)) := by
        rw [Dist.E_add, Dist.E_const, Dist.E_const_mul]
    _ ≤ ((T.B o).card / 36 + (T.B o).card * (1 / 36)) + 2 * (T.B o).card / N * (N / 72) := by
        have h4 := mul_le_mul_of_nonneg_left hδ36 hBpos.le
        have h5 := mul_le_mul_of_nonneg_left h3 hcoef
        linarith
    _ = (T.B o).card / 12 := by
        field_simp
        ring

end Miss

open Classical in
/-- **Lemma 5.2 (with Lemma 5.1)**, the field `miss` of `TrainSpec` for `train`: in a complete
class, the ideal correction misses at most a fraction `1/12` of the positive cells in
expectation. -/
theorem train_miss {n : ℕ} : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    Dstar ≤ T.D → T.D ≤ n → n * T.D ≤ 2 * T.F.card →
    (train T m).E (ord π) (fun out =>
        if out.complete then ((T.B (ord π) \ T.cstar (ord π) out).card : ℝ) else 0)
      ≤ (T.B (ord π)).card / 12 := by
  intro T m π _ hDn _
  by_cases hF : T.F.Nonempty
  swap
  · -- an empty table: the class is incomplete
    rw [train_of_empty T m hF, Alg.E_pure]
    simp only [incompleteOut, Bool.false_eq_true, ite_false]
    positivity
  rw [train_E T m (ord π) hF]
  by_cases hB : (T.B (ord π)).Nonempty
  swap
  · -- no positive cells: nothing can be missed
    have hB0 : T.B (ord π) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    refine Dist.E_le_of_forall_le _ fun pilots _ => Dist.E_le_of_forall_le _ fun refs _ =>
      Dist.E_le_of_forall_le _ fun batch _ => ?_
    rw [hB0]
    simp
  have : Inhabited (Cell n) := cellInh (T.n_pos hF)
  refine Dist.E_le_of_forall_le _ fun pilots _ => ?_
  -- given completeness, the first `N` records are independent and uniform on `B`
  have hbatch : ∀ refs : Copy n → Fin b0 → Fin T.D,
      (batchDist T hF m).E (fun batch =>
        if (trainFn T m (ord π) pilots refs batch).complete then
          ((T.B (ord π) \ T.cstar (ord π) (trainFn T m (ord π) pilots refs batch)).card : ℝ)
        else 0)
      = ((Dist.uniformOn T.F hF).iid m).P (fun c => NOf n T.D ≤ (recs c (T.B (ord π))).length)
        * ((Dist.uniformOn (T.B (ord π)) hB).iid (NOf n T.D)).E (fun e =>
          ((T.B (ord π) \ Miss.candRule T (ord π) pilots refs
            (retOf T (ord π) pilots e)).card : ℝ)) := by
    intro refs
    refine Eq.trans ?_ (first_records_uniform T.F (T.B (ord π)) hF hB (Finset.filter_subset _ _)
      m (NOf n T.D) (fun e => ((T.B (ord π) \ Miss.candRule T (ord π) pilots refs
        (retOf T (ord π) pilots e)).card : ℝ)))
    refine Dist.E_congr _ fun batch _ => ?_
    rw [trainFn_eq]
    by_cases h : NOf n T.D ≤ (recs batch (T.B (ord π))).length
    · rw [ite_eq_left h, ite_eq_left h, Miss.cstar_trainOut]
      simp [trainOut]
    · rw [ite_eq_right h, ite_eq_right h]
      simp [incompleteOut]
  simp only [hbatch]
  calc (refsDist T).E (fun refs =>
        ((Dist.uniformOn T.F hF).iid m).P (fun c => NOf n T.D ≤ (recs c (T.B (ord π))).length)
          * ((Dist.uniformOn (T.B (ord π)) hB).iid (NOf n T.D)).E (fun e =>
            ((T.B (ord π) \ Miss.candRule T (ord π) pilots refs
              (retOf T (ord π) pilots e)).card : ℝ)))
      ≤ (refsDist T).E (fun refs =>
          ((Dist.uniformOn (T.B (ord π)) hB).iid (NOf n T.D)).E (fun e =>
            ((T.B (ord π) \ Miss.candRule T (ord π) pilots refs
              (retOf T (ord π) pilots e)).card : ℝ))) := by
        refine Dist.E_mono' _ fun refs => ?_
        have hP1 := Dist.P_le_one ((Dist.uniformOn T.F hF).iid m)
          (fun c => NOf n T.D ≤ (recs c (T.B (ord π))).length)
        have hX0 : 0 ≤ ((Dist.uniformOn (T.B (ord π)) hB).iid (NOf n T.D)).E (fun e =>
            ((T.B (ord π) \ Miss.candRule T (ord π) pilots refs
              (retOf T (ord π) pilots e)).card : ℝ)) :=
          Dist.E_nonneg _ fun e _ => Nat.cast_nonneg _
        exact mul_le_of_le_one_left hX0 hP1
    _ ≤ (T.B (ord π)).card / 12 := Miss.miss_refs_records T π pilots hB hDn _ rfl

end GenSort
