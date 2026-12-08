import GenSort.Learner.Train.Basic
import GenSort.Tools.Chernoff

/-!
# Lemma 5.3, rank correction: at most `f/36` cells are flipped in expectation

For every list `ret` of stars, the expected number of cells flipped by the rank correction over
the references is at most `D/(b₀ + 1)` per star (`rankFlipOf_E_card_le`).  At a star `v`, the cell
with head `x` is flipped with probability `(a/D)^{b₀}`, where `a` is the number of slots of `v`
whose content ranks strictly below `x`; the cells of `v` have distinct heads in distinct slots,
strictly ordered by rank, so these numbers `a` are dominated by distinct elements of
`{0, …, D - 1}`, and `∑_{j < D} (j/D)^{b₀} ≤ D/(b₀ + 1)`.

The helper lemmas are in the namespace `GenSort.L53`, so that their names cannot clash with the
shared lemmas of `Basic.lean`, which this file uses (`rankAbove_irrefl`, `rankAbove_asymm`,
`rankAbove_trans`, `rankAbove_trichotomous`, `Table.exists_slot`, `Table.eq_of_head_star`,
`Dist.E_E_comm`).
-/

noncomputable section

namespace GenSort

variable {n : ℕ}

namespace L53

/-! ### Independent draws that all satisfy a condition -/

/-- In a family of independent tuples of `b` independent draws from `d`, all the draws of the
tuple `v` satisfy `P` with probability `P(one draw)^b`.  The number `b` is a variable here and
the decidability instance of the conjunction is arbitrary, so that nothing can be evaluated when
the lemma is used with `b = b₀`. -/
theorem pi_pi_E_forall {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (d : Dist Ω) (b : ℕ)
    (v : ι) (P : Ω → Prop) [DecidablePred P]
    {inst : ∀ refs : ι → Fin b → Ω, Decidable (∀ r, P (refs v r))} :
    (Dist.pi fun _ : ι => Dist.pi fun _ : Fin b => d).E
        (fun refs => @ite ℝ (∀ r, P (refs v r)) (inst refs) 1 0)
      = (d.E fun s => if P s then 1 else 0) ^ b := by
  have h : ∀ refs : ι → Fin b → Ω,
      @ite ℝ (∀ r, P (refs v r)) (inst refs) 1 0
        = (fun rv : Fin b → Ω => ∏ r : Fin b, if P (rv r) then (1 : ℝ) else 0) (refs v) := by
    intro refs
    by_cases hall : ∀ r, P (refs v r)
    · rw [ite_eq_left hall]
      exact (Finset.prod_eq_one fun r _ => ite_eq_left (hall r)).symm
    · rw [ite_eq_right hall]
      obtain ⟨r, hr⟩ := not_forall.mp hall
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)).symm
  simp only [h]
  rw [Dist.pi_E_eval (fun _ : ι => Dist.pi fun _ : Fin b => d) v
    (fun rv : Fin b → Ω => ∏ r : Fin b, if P (rv r) then (1 : ℝ) else 0)]
  rw [Dist.pi_E_prod (fun _ : Fin b => d) (fun _ s => if P s then 1 else 0), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-! ### The cells and the slots of one star -/

section Star

variable (T : Table n)

/-- The cells of the star `v`. -/
def cellsAt (v : Copy n) : Finset (Cell n) := T.F.filter fun c => T.star c = v

theorem mem_cellsAt {v : Copy n} {c : Cell n} : c ∈ cellsAt T v ↔ c ∈ T.F ∧ T.star c = v := by
  simp [cellsAt]

/-- Two cells of one star with the same head are equal. -/
theorem eq_of_head_eq {v : Copy n} {c c' : Cell n} (hc : c ∈ cellsAt T v) (hc' : c' ∈ cellsAt T v)
    (hh : T.head c = T.head c') : c = c' := by
  obtain ⟨hcF, hcv⟩ := (mem_cellsAt T).mp hc
  obtain ⟨hcF', hcv'⟩ := (mem_cellsAt T).mp hc'
  exact T.eq_of_head_star hcF hcF' hh (hcv.trans hcv'.symm)

theorem head_mem_N {v : Copy n} {c : Cell n} (hc : c ∈ cellsAt T v) : T.head c ∈ T.N v := by
  obtain ⟨hcF, hcv⟩ := (mem_cellsAt T).mp hc
  exact (T.mem_N v _).mpr ⟨c, hcF, hcv, rfl⟩

variable (ret : List (Copy n))

/-- The number of slots of the star `v` whose content ranks strictly below the left copy `x`
(blank slots included): a reference of `v` allows the flip of the cell of `x` iff it is one of
these slots. -/
def aboveCount (v x : Copy n) : ℕ :=
  (Finset.univ.filter fun s : Fin T.D => aboveSlot T ret x (T.slot v s)).card

/-- The number of cells of the star `v` whose head ranks strictly above the head of `c`. -/
def higher (v : Copy n) (c : Cell n) : ℕ :=
  ((cellsAt T v).filter fun c' => rankAbove T ret (T.head c') (T.head c)).card

/-- The slot of the head of `c` and the slots of the heads ranking above it are distinct slots
that do not rank below the head of `c`. -/
theorem aboveCount_add_higher {v : Copy n} {c : Cell n} (hc : c ∈ cellsAt T v) :
    aboveCount T ret v (T.head c) + higher T ret v c + 1 ≤ T.D := by
  classical
  unfold aboveCount higher
  set S := (cellsAt T v).filter fun c' => rankAbove T ret (T.head c') (T.head c) with hS
  set A := Finset.univ.filter fun s : Fin T.D => aboveSlot T ret (T.head c) (T.slot v s) with hA
  set A' := Finset.univ.filter fun s : Fin T.D => ¬ aboveSlot T ret (T.head c) (T.slot v s)
    with hA'
  have hcS : c ∉ S := by
    rw [hS, Finset.mem_filter]
    exact fun h => rankAbove_irrefl T ret _ h.2
  have hsub : insert c S ⊆ cellsAt T v := by
    intro c' hc'
    rcases Finset.mem_insert.mp hc' with rfl | h
    · exact hc
    · exact (Finset.mem_filter.mp h).1
  have h1 : ((insert c S).image fun c' => some (T.head c')) ⊆ A'.image (T.slot v) := by
    intro y hy
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s, hs⟩ := T.exists_slot (head_mem_N T (hsub hc'))
    refine Finset.mem_image.mpr ⟨s, ?_, hs⟩
    rw [hA', Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hs, aboveSlot_some]
    rcases Finset.mem_insert.mp hc' with rfl | h
    · exact rankAbove_irrefl T ret _
    · exact rankAbove_asymm T ret (Finset.mem_filter.mp h).2
  have h2 : ((insert c S).image fun c' => some (T.head c')).card = S.card + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_insert_of_notMem hcS]
    intro a ha b hb hab
    exact eq_of_head_eq T (hsub ha) (hsub hb) (Option.some.inj hab)
  have h3 := Finset.card_le_card h1
  have h4 : (A'.image (T.slot v)).card ≤ A'.card := Finset.card_image_le
  have h5 : A.card + A'.card = T.D := by
    rw [hA, hA', Finset.card_filter_add_card_filter_not]
    simp
  omega

/-- Distinct cells of one star have different numbers of cells ranking above them. -/
theorem higher_ne {v : Copy n} {c c' : Cell n} (hc : c ∈ cellsAt T v) (hc' : c' ∈ cellsAt T v)
    (hne : c ≠ c') : higher T ret v c ≠ higher T ret v c' := by
  have key : ∀ {a b : Cell n}, a ∈ cellsAt T v → rankAbove T ret (T.head a) (T.head b) →
      higher T ret v a < higher T ret v b := by
    intro a b ha hab
    unfold higher
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, ?_⟩
      rw [Finset.mem_filter]
      exact fun h => rankAbove_irrefl T ret _ h.2
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, rankAbove_trans T ret hd.2 hab⟩
  have hh : T.head c ≠ T.head c' := fun h => hne (eq_of_head_eq T hc hc' h)
  rcases rankAbove_trichotomous T ret hh with h | h
  · exact (key hc h).ne
  · exact (key hc' h).ne'

/-- `∑_{j < D} (j/D)^b ≤ D/(b + 1)`. -/
theorem sum_range_div_pow_le (D b : ℕ) (hD : 0 < D) :
    (∑ j ∈ Finset.range D, ((j : ℝ) / D) ^ b) ≤ (D : ℝ) / (b + 1) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h := sum_range_pow_le D b
  simp only [div_pow]
  rw [← Finset.sum_div, div_le_iff₀ (pow_pos hD' b)]
  calc (∑ j ∈ Finset.range D, (j : ℝ) ^ b) ≤ (D : ℝ) ^ (b + 1) / (b + 1) := h
    _ = (D : ℝ) / (b + 1) * (D : ℝ) ^ b := by rw [pow_succ]; ring

/-- At one star, the flip probabilities of its cells sum to at most `D/(b₀ + 1)`: the numbers
`aboveCount` of the cells are dominated by distinct elements of `{0, …, D - 1}`. -/
theorem sum_cellsAt_le (v : Copy n) :
    (∑ c ∈ cellsAt T v, ((aboveCount T ret v (T.head c) : ℝ) / T.D) ^ b0)
      ≤ (T.D : ℝ) / (b0 + 1) := by
  classical
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  have hDn := T.D_pos
  set φ : Cell n → ℕ := fun c => T.D - 1 - higher T ret v c with hφ
  have hle : ∀ c ∈ cellsAt T v, aboveCount T ret v (T.head c) ≤ φ c := by
    intro c hc
    have := aboveCount_add_higher T ret hc
    simp only [hφ]
    omega
  have hinj : Set.InjOn φ (cellsAt T v) := by
    intro c hc c' hc' h
    by_contra hne
    have h1 := aboveCount_add_higher T ret hc
    have h2 := aboveCount_add_higher T ret hc'
    have h3 := higher_ne T ret hc hc' hne
    simp only [hφ] at h
    omega
  have hmem : (cellsAt T v).image φ ⊆ Finset.range T.D := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    simp only [hφ, Finset.mem_range]
    omega
  calc (∑ c ∈ cellsAt T v, ((aboveCount T ret v (T.head c) : ℝ) / T.D) ^ b0)
      ≤ ∑ c ∈ cellsAt T v, ((φ c : ℝ) / T.D) ^ b0 := by
        refine Finset.sum_le_sum fun c hc => ?_
        have h : (aboveCount T ret v (T.head c) : ℝ) ≤ φ c := by exact_mod_cast hle c hc
        gcongr
    _ = ∑ j ∈ (cellsAt T v).image φ, ((j : ℝ) / T.D) ^ b0 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ j ∈ Finset.range T.D, ((j : ℝ) / T.D) ^ b0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hmem fun j _ _ => by positivity
    _ ≤ (T.D : ℝ) / (b0 + 1) := sum_range_div_pow_le T.D b0 T.D_pos

/-! ### The expectation over the references -/

/-- One reference: a uniform slot of `v` ranks strictly below `x` with probability
`aboveCount/D`. -/
theorem slotDist_E_above (v x : Copy n) :
    (slotDist T).E (fun s => if aboveSlot T ret x (T.slot v s) then 1 else 0)
      = (aboveCount T ret v x : ℝ) / T.D := by
  unfold aboveCount
  refine (Dist.uniformOn_E _ _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_boole]

/-- The cell `c` is flipped with probability `(aboveCount/D)^{b₀}`: the `b₀` references of its
star are independent uniform slots. -/
theorem refsDist_E_flip (c : Cell n) :
    (refsDist T).E (fun refs =>
        if ∀ r : Fin b0, aboveSlot T ret (T.head c) (T.slot (T.star c) (refs (T.star c) r))
          then 1 else 0)
      = ((aboveCount T ret (T.star c) (T.head c) : ℝ) / T.D) ^ b0 := by
  refine (pi_pi_E_forall (slotDist T) b0 (T.star c)
    (fun s => aboveSlot T ret (T.head c) (T.slot (T.star c) s))).trans ?_
  rw [slotDist_E_above]

/-- **Rank correction, for a fixed list of stars.**  For every list `ret` of stars, the expected
number of cells flipped by the rank correction is at most `D/(b₀ + 1)` per star of the table. -/
theorem rankFlipOf_E_card_le :
    (refsDist T).E (fun refs => ((rankFlipOf T ret refs).card : ℝ))
      ≤ (T.F.image T.star).card * ((T.D : ℝ) / (b0 + 1)) := by
  classical
  have h1 : ∀ refs : Copy n → Fin b0 → Fin T.D,
      ((rankFlipOf T ret refs).card : ℝ) = ∑ c ∈ T.F,
        if ∀ r : Fin b0, aboveSlot T ret (T.head c) (T.slot (T.star c) (refs (T.star c) r))
          then (1 : ℝ) else 0 := by
    intro refs
    unfold rankFlipOf
    rw [Finset.sum_boole]
  simp only [h1]
  rw [Dist.E_sum]
  simp only [refsDist_E_flip]
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.star) (t := T.F.image T.star)
    (fun c hc => Finset.mem_image_of_mem _ hc)]
  calc (∑ v ∈ T.F.image T.star, ∑ c ∈ T.F with T.star c = v,
          ((aboveCount T ret (T.star c) (T.head c) : ℝ) / T.D) ^ b0)
      ≤ ∑ v ∈ T.F.image T.star, (T.D : ℝ) / (b0 + 1) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h := sum_cellsAt_le T ret v
        unfold cellsAt at h
        refine le_trans (le_of_eq ?_) h
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [(Finset.mem_filter.mp hc).2]
    _ = (T.F.image T.star).card * ((T.D : ℝ) / (b0 + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- There are at most `2n` stars, and `2nD ≤ 4f`. -/
theorem stars_mul_le (hnD : n * T.D ≤ 2 * T.F.card) :
    ((T.F.image T.star).card : ℝ) * ((T.D : ℝ) / (b0 + 1)) ≤ T.F.card / 36 := by
  have h1 : (T.F.image T.star).card * T.D ≤ 4 * T.F.card := by
    have := Nat.mul_le_mul_right T.D T.stars_card
    nlinarith
  have h1' : ((T.F.image T.star).card : ℝ) * T.D ≤ 4 * T.F.card := by exact_mod_cast h1
  have hb : ((b0 : ℕ) : ℝ) + 1 = 144 := by norm_num [b0]
  rw [hb]
  linarith

end Star

end L53

/-- **Lemma 5.3, rank correction** (the field `rankFlip_card` of `TrainSpec`): the rank
correction flips at most `4f/(b₀ + 1) = f/36` cells in expectation. -/
theorem train_rankFlip_card {n : ℕ} : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    Dstar ≤ T.D → T.D ≤ n → n * T.D ≤ 2 * T.F.card →
    (train T m).E (ord π) (fun out => (out.rankFlip.card : ℝ)) ≤ T.F.card / 36 := by
  intro T m π _ _ hnD
  by_cases hF : T.F.Nonempty
  · rw [train_E T m (ord π) hF]
    have := cellInh (T.n_pos hF)
    refine Dist.E_le_of_forall_le _ fun pilots _ => ?_
    rw [Dist.E_E_comm]
    refine Dist.E_le_of_forall_le _ fun batch _ => ?_
    by_cases hN : NOf n T.D ≤ (recs batch (T.B (ord π))).length
    · simp only [trainFn_eq, ite_eq_left hN, trainOut]
      exact le_trans (L53.rankFlipOf_E_card_le T _) (L53.stars_mul_le T hnD)
    · simp only [trainFn_eq, ite_eq_right hN, incompleteOut, Finset.card_empty, Nat.cast_zero,
        Dist.E_const]
      positivity
  · rw [train_of_empty T m hF, Alg.E_pure]
    simp only [incompleteOut, Finset.card_empty, Nat.cast_zero]
    positivity

end GenSort
