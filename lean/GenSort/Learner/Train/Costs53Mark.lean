import GenSort.Learner.Train.Basic

/-!
# Lemma 5.3, marks: the marked left copies have at most `f/36` cells in expectation

A marked left copy has a positive cell at the star of a retained record, and retained records
are unflagged.  So, for every batch, the number of cells of marked left copies is at most
`D · ∑_j [star of record j unflagged] · r(star of record j)`, where `r(v)` is the number of
positive cells of the star `v` (`card_marked_le`).  Over the pilots, a star `v` is unflagged with
probability `(1 - p)^{r(v)}` (`pilotsDist_E_unflagged`), and `r (1 - p)^r ≤ D/(e h₀)`
(`mul_pow_le`).  Hence the expectation is at most `N D² / (e h₀) ≤ f/(24 e) ≤ f/36`.

The bound holds for every batch and every tuple of records; only the expectation over the pilots
is used.  The helper lemmas are in the namespace `GenSort.L53`.
-/

noncomputable section

namespace GenSort

variable {n : ℕ}

namespace L53

/-! ### A real inequality -/

/-- `r (1 - p)^r ≤ 1/(e p)` for `0 < p ≤ 1`: from `1 - p ≤ e^{-p}` and `x e^{-x} ≤ 1/e`. -/
theorem real_mul_pow_le (r : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (r : ℝ) * (1 - p) ^ r ≤ 1 / (Real.exp 1 * p) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h2 : (1 - p) ^ r ≤ Real.exp (-p) ^ r := pow_le_pow_left₀ (by linarith) h1 r
  have h3 : Real.exp (-p) ^ r = Real.exp (-((r : ℝ) * p)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h4 : (r : ℝ) * p ≤ Real.exp ((r : ℝ) * p - 1) := by
    have := Real.add_one_le_exp ((r : ℝ) * p - 1)
    linarith
  have h5 : (r : ℝ) * Real.exp (-((r : ℝ) * p)) * (Real.exp 1 * p) ≤ 1 := by
    have h6 : Real.exp ((r : ℝ) * p - 1) * (Real.exp (-((r : ℝ) * p)) * Real.exp 1) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : (r : ℝ) * p - 1 + (-((r : ℝ) * p) + 1) = 0 := by ring
      rw [this, Real.exp_zero]
    calc (r : ℝ) * Real.exp (-((r : ℝ) * p)) * (Real.exp 1 * p)
        = (r : ℝ) * p * (Real.exp (-((r : ℝ) * p)) * Real.exp 1) := by ring
      _ ≤ Real.exp ((r : ℝ) * p - 1) * (Real.exp (-((r : ℝ) * p)) * Real.exp 1) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 1 := h6
  calc (r : ℝ) * (1 - p) ^ r ≤ (r : ℝ) * Real.exp (-((r : ℝ) * p)) := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)
    _ ≤ 1 / (Real.exp 1 * p) := by
        rw [le_div_iff₀ (by positivity)]
        exact h5

section Marks

variable (T : Table n)

/-- `r (1 - p)^r ≤ D/(e h₀)` for the pilot probability `p = min(1, h₀/D)`: if `p < 1` this is
`real_mul_pow_le`, and if `p = 1` the left side is `0`. -/
theorem mul_pow_le (r : ℕ) :
    (r : ℝ) * (1 - pilotP T) ^ r ≤ T.D / (Real.exp 1 * h0) := by
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  have hh : (0 : ℝ) < h0 := by
    have : 0 < h0 := by norm_num [h0, C0, tauInv, b0]
    exact_mod_cast this
  have hR : 0 ≤ (T.D : ℝ) / (Real.exp 1 * h0) := by positivity
  rcases le_or_gt T.D h0 with hle | hlt
  · have hp : pilotP T = 1 := by
      unfold pilotP
      rw [min_eq_right hle]
      exact div_self hD.ne'
    rw [hp, sub_self]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using hR
    · rw [zero_pow hr.ne', mul_zero]
      exact hR
  · have hp : pilotP T = h0 / T.D := by
      unfold pilotP
      rw [min_eq_left hlt.le]
    have hp0 : 0 < pilotP T := by
      rw [hp]
      positivity
    refine le_trans (real_mul_pow_le r (pilotP T) hp0 (pilotP_le_one T)) (le_of_eq ?_)
    rw [hp]
    field_simp

/-! ### Flags and the positive cells of a star -/

variable (o : Fin n → Fin n → Bool)

/-- The positive cells of the star `v`. -/
def posAt (v : Copy n) : Finset (Cell n) := (T.B o).filter fun c => T.star c = v

theorem mem_posAt {v : Copy n} {c : Cell n} :
    c ∈ posAt T o v ↔ c ∈ T.F ∧ cellPos o c = true ∧ T.star c = v := by
  unfold posAt
  rw [Finset.mem_filter, T.mem_B, and_assoc]

/-- The positive cells of a star have distinct heads. -/
theorem card_image_head_posAt (v : Copy n) :
    ((posAt T o v).image T.head).card = (posAt T o v).card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  obtain ⟨haF, _, hav⟩ := (mem_posAt T o).mp ha
  obtain ⟨hbF, _, hbv⟩ := (mem_posAt T o).mp hb
  exact T.eq_of_head_star haF hbF hab (hav.trans hbv.symm)

/-- A star is unflagged iff no head of its positive cells is a pilot. -/
theorem flaggedB_eq_false_iff_heads (pilots : Copy n → Bool) (v : Copy n) :
    T.flaggedB o pilots v = false ↔ ∀ x ∈ (posAt T o v).image T.head, pilots x = false := by
  rw [T.flaggedB_eq_false_iff]
  unfold Table.flagged
  constructor
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hcF, hpos, hv⟩ := (mem_posAt T o).mp hc
    by_contra hp
    exact h ⟨c, hcF, hv, (Bool.not_eq_false _).mp hp, hpos⟩
  · rintro h ⟨c, hcF, hv, hp, hpos⟩
    have h1 := h (T.head c) (Finset.mem_image_of_mem _ ((mem_posAt T o).mpr ⟨hcF, hpos, hv⟩))
    rw [hp] at h1
    exact Bool.noConfusion h1

/-! ### The expectation over the pilots -/

/-- No element of a set `H` of left copies is a pilot with probability `(1 - p)^{|H|}`, by
independence.  The decidability instance of the event is arbitrary. -/
theorem pilotsDist_E_none (H : Finset (Copy n))
    {inst : ∀ pilots : Copy n → Bool, Decidable (∀ x ∈ H, pilots x = false)} :
    (pilotsDist T).E (fun pilots => @ite ℝ (∀ x ∈ H, pilots x = false) (inst pilots) 1 0)
      = (1 - pilotP T) ^ H.card := by
  classical
  have h : ∀ pilots : Copy n → Bool,
      @ite ℝ (∀ x ∈ H, pilots x = false) (inst pilots) 1 0
        = ∏ x : Copy n, if x ∈ H then (if pilots x = true then (0 : ℝ) else 1) else 1 := by
    intro pilots
    by_cases hall : ∀ x ∈ H, pilots x = false
    · rw [ite_eq_left hall]
      refine (Finset.prod_eq_one fun x _ => ?_).symm
      by_cases hx : x ∈ H
      · simp [hx, hall x hx]
      · simp [hx]
    · rw [ite_eq_right hall]
      obtain ⟨x, hx⟩ := not_forall.mp hall
      obtain ⟨hxH, hp⟩ := Classical.not_imp.mp hx
      refine (Finset.prod_eq_zero (Finset.mem_univ x) ?_).symm
      simp [hxH, (Bool.not_eq_false _).mp hp]
  simp only [h]
  unfold pilotsDist
  rw [Dist.pi_E_prod (fun _ : Copy n => pilotDist T)
    (fun x b => if x ∈ H then (if b = true then (0 : ℝ) else 1) else 1)]
  have h2 : ∀ x : Copy n,
      (pilotDist T).E (fun b => if x ∈ H then (if b = true then (0 : ℝ) else 1) else 1)
        = if x ∈ H then 1 - pilotP T else 1 := by
    intro x
    by_cases hx : x ∈ H
    · simp only [hx, ite_true]
      rw [pilotDist_E]
      simp
    · simp only [hx, ite_false]
      exact Dist.E_const _ 1
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **A star with `r` positive cells is unflagged with probability `(1 - p)^r`.** -/
theorem pilotsDist_E_unflagged (v : Copy n) :
    (pilotsDist T).E (fun pilots => if T.flaggedB o pilots v = false then 1 else 0)
      = (1 - pilotP T) ^ (posAt T o v).card := by
  classical
  rw [← card_image_head_posAt T o v, ← pilotsDist_E_none T ((posAt T o v).image T.head)]
  refine Dist.E_congr _ fun pilots _ => ?_
  exact if_congr (flaggedB_eq_false_iff_heads T o pilots v) rfl rfl

/-! ### The cells of marked left copies, for every tuple of records -/

/-- A retained record is unflagged. -/
theorem flaggedB_of_mem_retIdx (pilots : Copy n → Bool) {N : ℕ} (e : Fin N → Cell n) {j : Fin N}
    (h : j ∈ retIdx T o pilots e) : T.flaggedB o pilots (T.star (e j)) = false := by
  unfold retIdx retIdxOf at h
  have h1 := mem_of_mem_scanList T _ e h
  rw [mem_scanOrder] at h1
  unfold unflagged at h1
  exact (Finset.mem_filter.mp h1).2

/-- **The cells of marked left copies**, for arbitrary records `e`: a marked left copy is the
head of a positive cell at the star of an unflagged record, and every left copy has at most `D`
cells. -/
theorem card_marked_le (pilots : Copy n → Bool) {N : ℕ} (e : Fin N → Cell n)
    [DecidablePred fun c : Cell n => T.marked o (retOf T o pilots e) (T.head c)] :
    (T.F.filter fun c => T.marked o (retOf T o pilots e) (T.head c)).card
      ≤ ∑ j : Fin N, if T.flaggedB o pilots (T.star (e j)) = false
          then (posAt T o (T.star (e j))).card * T.D else 0 := by
  classical
  have hsub : (T.F.filter fun c => T.marked o (retOf T o pilots e) (T.head c)) ⊆
      (Finset.univ.filter fun j : Fin N => T.flaggedB o pilots (T.star (e j)) = false).biUnion
        fun j => (posAt T o (T.star (e j))).biUnion
          fun c' => T.F.filter fun c => T.head c = T.head c' := by
    intro c hc
    obtain ⟨hcF, c', hc'F, hhead, hret, hpos⟩ := Finset.mem_filter.mp hc
    unfold retOf at hret
    obtain ⟨j, hj, hjs⟩ := List.mem_map.mp hret
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, flaggedB_of_mem_retIdx T o pilots e hj⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨c', (mem_posAt T o).mpr ⟨hc'F, hpos, hjs.symm⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hcF, hhead.symm⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hfl
  · refine le_trans Finset.card_biUnion_le ?_
    refine le_trans (Finset.sum_le_sum fun c' _ => T.head_card (T.head c')) ?_
    rw [Finset.sum_const, smul_eq_mul]
  · exact le_rfl

/-- The expectation over the pilots of the bound of `card_marked_le`, for arbitrary records. -/
theorem pilotsDist_E_bound {N : ℕ} (e : Fin N → Cell n) :
    (pilotsDist T).E (fun pilots => ∑ j : Fin N,
        if T.flaggedB o pilots (T.star (e j)) = false
          then ((posAt T o (T.star (e j))).card : ℝ) * T.D else 0)
      ≤ N * (T.D / (Real.exp 1 * h0) * T.D) := by
  rw [Dist.E_sum]
  have h : ∀ j : Fin N,
      (pilotsDist T).E (fun pilots => if T.flaggedB o pilots (T.star (e j)) = false
          then ((posAt T o (T.star (e j))).card : ℝ) * T.D else 0)
        ≤ T.D / (Real.exp 1 * h0) * T.D := by
    intro j
    have h1 : ∀ pilots : Copy n → Bool,
        (if T.flaggedB o pilots (T.star (e j)) = false
          then ((posAt T o (T.star (e j))).card : ℝ) * T.D else 0)
        = ((posAt T o (T.star (e j))).card : ℝ) * T.D
            * (if T.flaggedB o pilots (T.star (e j)) = false then 1 else 0) := by
      intro pilots
      split_ifs <;> simp
    simp only [h1]
    rw [Dist.E_const_mul, pilotsDist_E_unflagged]
    have h2 := mul_pow_le T (posAt T o (T.star (e j))).card
    calc ((posAt T o (T.star (e j))).card : ℝ) * T.D
          * (1 - pilotP T) ^ (posAt T o (T.star (e j))).card
        = ((posAt T o (T.star (e j))).card : ℝ)
            * (1 - pilotP T) ^ (posAt T o (T.star (e j))).card * T.D := by ring
      _ ≤ T.D / (Real.exp 1 * h0) * T.D := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  calc (∑ j : Fin N, (pilotsDist T).E (fun pilots =>
          if T.flaggedB o pilots (T.star (e j)) = false
            then ((posAt T o (T.star (e j))).card : ℝ) * T.D else 0))
      ≤ ∑ _j : Fin N, (T.D : ℝ) / (Real.exp 1 * h0) * T.D := Finset.sum_le_sum fun j _ => h j
    _ = N * (T.D / (Real.exp 1 * h0) * T.D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The constants -/

/-- `N D² ≤ 6 C₀ f / τ`: as `k + 1 > τ D` and `D ≤ n`, `(q + 1) D ≤ 3n/τ`, and `n D ≤ 2f`. -/
theorem NOf_mul_le (hDn : T.D ≤ n) (hnD : n * T.D ≤ 2 * T.F.card) :
    NOf n T.D * T.D * T.D ≤ 6 * C0 * tauInv * T.F.card := by
  have ht : 0 < tauInv := by norm_num [tauInv, b0]
  have h1 : qOf n T.D * (kOf T.D + 1) ≤ 2 * n := Nat.div_mul_le_self _ _
  have h2 : T.D < tauInv * (T.D / tauInv + 1) := Nat.lt_mul_div_succ T.D ht
  have h3 : (qOf n T.D + 1) * T.D ≤ 3 * n * tauInv := by
    have h4 : qOf n T.D * T.D ≤ qOf n T.D * ((kOf T.D + 1) * tauInv) := by
      refine Nat.mul_le_mul_left _ ?_
      unfold kOf
      rw [mul_comm]
      exact h2.le
    have h5 : qOf n T.D * ((kOf T.D + 1) * tauInv) ≤ 2 * n * tauInv := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ h1
    have h6 : T.D ≤ n * tauInv := le_trans hDn (Nat.le_mul_of_pos_right _ ht)
    rw [add_mul, one_mul]
    linarith
  calc NOf n T.D * T.D * T.D = C0 * ((qOf n T.D + 1) * T.D) * T.D := by
        unfold NOf
        ring
    _ ≤ C0 * (3 * n * tauInv) * T.D := by gcongr
    _ = 3 * C0 * tauInv * (n * T.D) := by ring
    _ ≤ 3 * C0 * tauInv * (2 * T.F.card) := by gcongr
    _ = 6 * C0 * tauInv * T.F.card := by ring

/-- `N D² / (e h₀) ≤ f/(24 e) ≤ f/36`. -/
theorem marks_bound (hDn : T.D ≤ n) (hnD : n * T.D ≤ 2 * T.F.card) :
    (NOf n T.D : ℝ) * (T.D / (Real.exp 1 * h0) * T.D) ≤ T.F.card / 36 := by
  have he : (3 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hN : (NOf n T.D : ℝ) * T.D * T.D ≤ 6 * C0 * tauInv * T.F.card := by
    exact_mod_cast NOf_mul_le T hDn hnD
  have hh0 : (h0 : ℝ) = 144 * C0 * tauInv := by
    unfold h0
    push_cast
    ring
  have hK : (0 : ℝ) < 144 * C0 * tauInv := by
    have : 0 < 144 * C0 * tauInv := by norm_num [C0, tauInv, b0]
    exact_mod_cast this
  have hpos : 0 < Real.exp 1 * (144 * (C0 : ℝ) * tauInv) := mul_pos (Real.exp_pos 1) hK
  rw [hh0]
  have hrw : (NOf n T.D : ℝ) * (T.D / (Real.exp 1 * (144 * C0 * tauInv)) * T.D)
      = (NOf n T.D : ℝ) * T.D * T.D / (Real.exp 1 * (144 * C0 * tauInv)) := by ring
  rw [hrw, div_le_div_iff₀ hpos (by norm_num)]
  calc (NOf n T.D : ℝ) * T.D * T.D * 36 ≤ 6 * C0 * tauInv * T.F.card * 36 := by linarith
    _ = T.F.card * (3 / 2 * (144 * C0 * tauInv)) := by ring
    _ ≤ T.F.card * (Real.exp 1 * (144 * C0 * tauInv)) := by gcongr

end Marks

end L53

open Classical in
/-- **Lemma 5.3, marks** (the field `marked_cells` of `TrainSpec`): the marked left copies have
at most `f/36` cells in expectation. -/
theorem train_marked_cells {n : ℕ} : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    Dstar ≤ T.D → T.D ≤ n → n * T.D ≤ 2 * T.F.card →
    (train T m).E (ord π) (fun out =>
        ((T.F.filter fun c => T.marked (ord π) out.ret (T.head c)).card : ℝ))
      ≤ T.F.card / 36 := by
  intro T m π _ hDn hnD
  have hnil : ∀ pilots : Copy n → Bool,
      (T.F.filter fun c => T.marked (ord π) (incompleteOut pilots).ret (T.head c)) = ∅ := by
    intro pilots
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro c _ ⟨c', _, _, hret, _⟩
    exact absurd hret List.not_mem_nil
  by_cases hF : T.F.Nonempty
  · rw [train_E T m (ord π) hF]
    have := cellInh (T.n_pos hF)
    have hpt : ∀ (pilots : Copy n → Bool) (refs : Copy n → Fin b0 → Fin T.D)
        (batch : Fin m → Cell n),
        ((T.F.filter fun c =>
            T.marked (ord π) (trainFn T m (ord π) pilots refs batch).ret (T.head c)).card : ℝ)
          ≤ ∑ j : Fin (NOf n T.D),
              if T.flaggedB (ord π) pilots
                  (T.star (firstRecs batch (T.B (ord π)) (NOf n T.D) j)) = false
                then ((L53.posAt T (ord π)
                  (T.star (firstRecs batch (T.B (ord π)) (NOf n T.D) j))).card : ℝ) * T.D
                else 0 := by
      intro pilots refs batch
      rw [trainFn_eq]
      by_cases hN : NOf n T.D ≤ (recs batch (T.B (ord π))).length
      · rw [ite_eq_left hN]
        have h := L53.card_marked_le T (ord π) pilots (firstRecs batch (T.B (ord π)) (NOf n T.D))
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        exact h'
      · rw [ite_eq_right hN, hnil, Finset.card_empty, Nat.cast_zero]
        exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    refine le_trans (Dist.E_mono' _ fun pilots => Dist.E_mono' _ fun refs =>
      Dist.E_mono' _ fun batch => hpt pilots refs batch) ?_
    simp only [Dist.E_const]
    rw [Dist.E_E_comm]
    refine Dist.E_le_of_forall_le _ fun batch _ => ?_
    exact le_trans (L53.pilotsDist_E_bound T (ord π) _) (L53.marks_bound T hDn hnD)
  · rw [train_of_empty T m hF, Alg.E_pure, hnil, Finset.card_empty, Nat.cast_zero]
    positivity

end GenSort
