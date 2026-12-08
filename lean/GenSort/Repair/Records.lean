import GenSort.Core.Dist

/-!
# Records of a uniformly random order

Probability and analysis facts used in the counting part of the proof of Theorem 8.1.

A uniformly random linear order of a finite type `α` is a uniformly random bijection
`e : α ≃ Fin N` (the position map); `x` comes before `y` when `e x < e y`.

* `card_mul_firstCount_le`: a fixed element of a subset `T` is first among `T` with probability
  at most `1 / |T|` (by symmetry: transpositions).
* `ordDist_E_records`: for every `val : α → ℕ`, the expected number of *strict records* of `val`
  along the random order restricted to `S` is at most `H_{|S|} ≤ 1 + ln (1 + |S|)`.
* `sum_log_le`: `∑ u, ln (1 + s u) ≤ n ln (1 + m / n)` when `∑ u, s u ≤ m` (concavity).
-/

namespace GenSort

namespace Repair

open Finset

section Records

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}

/-- `x` is first among `T` in the order `e`. -/
def IsFirst (e : α ≃ Fin N) (T : Finset α) (x : α) : Prop := ∀ y ∈ T, e x ≤ e y

instance (e : α ≃ Fin N) (T : Finset α) (x : α) : Decidable (IsFirst e T x) := by
  unfold IsFirst; infer_instance

/-- The number of orders in which `x` is first among `T`. -/
def firstCount (N : ℕ) (T : Finset α) (x : α) : ℕ :=
  (univ.filter fun e : α ≃ Fin N => IsFirst e T x).card

/-- Symmetry: composing with the transposition of `x` and `x'` maps the orders in which `x` is
first among `T` injectively to those in which `x'` is first. -/
theorem firstCount_le (T : Finset α) {x x' : α} (hx : x ∈ T) (hx' : x' ∈ T) :
    firstCount N T x ≤ firstCount N T x' := by
  unfold firstCount
  refine Finset.card_le_card_of_injOn (fun e => (Equiv.swap x x').trans e) ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
    intro y hy
    have hy' : Equiv.swap x x' y ∈ T := by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    simpa using he _ hy'
  · intro e1 _ e2 _ h
    apply Equiv.ext
    intro z
    have := congrArg (fun e : α ≃ Fin N => e (Equiv.swap x x' z)) h
    simpa using this

theorem card_filter_isFirst_le_one (e : α ≃ Fin N) (T : Finset α) :
    (T.filter (IsFirst e T)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact e.injective (le_antisymm (ha.2 b hb.1) (hb.2 a ha.1))

/-- A fixed element of `T` is first among `T` with probability at most `1 / |T|`. -/
theorem card_mul_firstCount_le (T : Finset α) {x : α} (hx : x ∈ T) :
    T.card * firstCount N T x ≤ Fintype.card (α ≃ Fin N) := by
  calc T.card * firstCount N T x = ∑ _x' ∈ T, firstCount N T x := by simp
    _ ≤ ∑ x' ∈ T, firstCount N T x' := Finset.sum_le_sum fun x' hx' => firstCount_le T hx hx'
    _ = ∑ x' ∈ T, ∑ e : α ≃ Fin N, if IsFirst e T x' then 1 else 0 := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [firstCount, Finset.card_filter]
    _ = ∑ e : α ≃ Fin N, ∑ x' ∈ T, if IsFirst e T x' then 1 else 0 := Finset.sum_comm
    _ = ∑ e : α ≃ Fin N, (T.filter (IsFirst e T)).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _e : α ≃ Fin N, 1 := Finset.sum_le_sum fun e _ => card_filter_isFirst_le_one e T
    _ = Fintype.card (α ≃ Fin N) := by simp

/-- The strict records of `val` along the order with keys `κ`, restricted to `S`: the elements
of `S` whose value exceeds the values of all elements of `S` with a smaller key. -/
def recSet (S : Finset α) (κ val : α → ℕ) : Finset α :=
  S.filter fun x => ∀ x' ∈ S, κ x' < κ x → val x' < val x

theorem mem_recSet {S : Finset α} {κ val : α → ℕ} {x : α} :
    x ∈ recSet S κ val ↔ x ∈ S ∧ ∀ x' ∈ S, κ x' < κ x → val x' < val x := by
  simp [recSet]

/-- The elements of `S` whose value is at least that of `x`. -/
def upSet (S : Finset α) (val : α → ℕ) (x : α) : Finset α := S.filter fun x' => val x ≤ val x'

omit [Fintype α] [DecidableEq α] in
theorem mem_upSet_self {S : Finset α} {val : α → ℕ} {x : α} (hx : x ∈ S) : x ∈ upSet S val x := by
  simp [upSet, hx]

/-- A strict record is first among the elements of value at least its own. -/
theorem isFirst_of_mem_recSet (e : α ≃ Fin N) {S : Finset α} {val : α → ℕ} {x : α}
    (hx : x ∈ recSet S (fun y => (e y : ℕ)) val) : IsFirst e (upSet S val x) x := by
  rw [mem_recSet] at hx
  intro y hy
  simp only [upSet, Finset.mem_filter] at hy
  by_contra hlt
  have := hx.2 y hy.1 (by simpa using hlt)
  omega

omit [Fintype α] in
/-- `∑_{x ∈ S} 1 / |{x' ∈ S : val x' ≥ val x}| ≤ H_{|S|}`. -/
theorem sum_inv_upSet_le (val : α → ℕ) (S : Finset α) :
    ∑ x ∈ S, (1 : ℝ) / (upSet S val x).card ≤ (harmonic S.card : ℝ) := by
  induction' hk : S.card with k ih generalizing S
  · rw [Finset.card_eq_zero] at hk
    subst hk
    simp
  · have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x0, hx0, hmin⟩ := S.exists_min_image val hne
    have hup0 : upSet S val x0 = S := by
      ext y; simp only [upSet, Finset.mem_filter, and_iff_left_iff_imp]; exact fun hy => hmin y hy
    have hcard : (S.erase x0).card = k := by
      rw [Finset.card_erase_of_mem hx0]; omega
    have ih' := ih (S.erase x0) hcard
    rw [← Finset.add_sum_erase S _ hx0, hup0, hk, harmonic_succ]
    have h1 : ∑ x ∈ S.erase x0, (1 : ℝ) / (upSet S val x).card
        ≤ ∑ x ∈ S.erase x0, (1 : ℝ) / (upSet (S.erase x0) val x).card := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hpos : 0 < (upSet (S.erase x0) val x).card :=
        Finset.card_pos.2 ⟨x, mem_upSet_self hx⟩
      have hsub : upSet (S.erase x0) val x ⊆ upSet S val x := by
        intro y hy
        simp only [upSet, Finset.mem_filter, Finset.mem_erase] at hy ⊢
        exact ⟨hy.1.2, hy.2⟩
      have hle : (upSet (S.erase x0) val x).card ≤ (upSet S val x).card :=
        Finset.card_le_card hsub
      apply div_le_div_of_nonneg_left zero_le_one
      · exact_mod_cast hpos
      · exact_mod_cast hle
    push_cast
    have : (1 : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := one_div _
    linarith

/-- The number of strict records, summed over all orders, is at most `H_{|S|}` times the number
of orders. -/
theorem sum_card_recSet_le (S : Finset α) (val : α → ℕ) :
    (∑ e : α ≃ Fin N, ((recSet S (fun y => (e y : ℕ)) val).card : ℝ))
      ≤ (Fintype.card (α ≃ Fin N) : ℝ) * (harmonic S.card : ℝ) := by
  have h1 : ∀ e : α ≃ Fin N, (recSet S (fun y => (e y : ℕ)) val).card
      ≤ ∑ x ∈ S, if IsFirst e (upSet S val x) x then 1 else 0 := by
    intro e
    rw [recSet, Finset.card_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hr : ∀ x' ∈ S, (e x' : ℕ) < (e x : ℕ) → val x' < val x
    · have : IsFirst e (upSet S val x) x :=
        isFirst_of_mem_recSet e (mem_recSet.2 ⟨hx, hr⟩)
      rw [ite_eq_left hr, ite_eq_left this]
    · rw [ite_eq_right hr]; exact Nat.zero_le _
  have h2 : (∑ e : α ≃ Fin N, (recSet S (fun y => (e y : ℕ)) val).card)
      ≤ ∑ x ∈ S, firstCount N (upSet S val x) x := by
    calc (∑ e : α ≃ Fin N, (recSet S (fun y => (e y : ℕ)) val).card)
        ≤ ∑ e : α ≃ Fin N, ∑ x ∈ S, if IsFirst e (upSet S val x) x then 1 else 0 :=
          Finset.sum_le_sum fun e _ => h1 e
      _ = ∑ x ∈ S, ∑ e : α ≃ Fin N, if IsFirst e (upSet S val x) x then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ x ∈ S, firstCount N (upSet S val x) x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [firstCount, Finset.card_filter]
  have h3 : ∀ x ∈ S, (firstCount N (upSet S val x) x : ℝ)
      ≤ (Fintype.card (α ≃ Fin N) : ℝ) * ((1 : ℝ) / (upSet S val x).card) := by
    intro x hx
    have hpos : (0 : ℝ) < (upSet S val x).card := by
      exact_mod_cast Finset.card_pos.2 ⟨x, mem_upSet_self hx⟩
    have hm := card_mul_firstCount_le (N := N) (upSet S val x) (mem_upSet_self hx)
    have hm' : ((upSet S val x).card : ℝ) * (firstCount N (upSet S val x) x : ℝ)
        ≤ (Fintype.card (α ≃ Fin N) : ℝ) := by exact_mod_cast hm
    rw [mul_one_div, le_div_iff₀ hpos]
    linarith
  calc (∑ e : α ≃ Fin N, ((recSet S (fun y => (e y : ℕ)) val).card : ℝ))
      = ((∑ e : α ≃ Fin N, (recSet S (fun y => (e y : ℕ)) val).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ((∑ x ∈ S, firstCount N (upSet S val x) x : ℕ) : ℝ) := by exact_mod_cast h2
    _ = ∑ x ∈ S, (firstCount N (upSet S val x) x : ℝ) := by push_cast; rfl
    _ ≤ ∑ x ∈ S, (Fintype.card (α ≃ Fin N) : ℝ) * ((1 : ℝ) / (upSet S val x).card) :=
        Finset.sum_le_sum h3
    _ = (Fintype.card (α ≃ Fin N) : ℝ) * ∑ x ∈ S, (1 : ℝ) / (upSet S val x).card := by
        rw [Finset.mul_sum]
    _ ≤ (Fintype.card (α ≃ Fin N) : ℝ) * (harmonic S.card : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_inv_upSet_le val S) (by positivity)

theorem harmonic_le_one_add_log' (r : ℕ) : (harmonic r : ℝ) ≤ 1 + Real.log (1 + r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · refine (harmonic_le_one_add_log r).trans ?_
    have h1 : (0 : ℝ) < r := by exact_mod_cast hr
    have := Real.log_le_log h1 (by linarith : (r : ℝ) ≤ 1 + r)
    linarith

variable (α) in
theorem univ_ord_nonempty : (Finset.univ : Finset (α ≃ Fin (Fintype.card α))).Nonempty :=
  ⟨Fintype.equivFin α, Finset.mem_univ _⟩

variable (α) in
/-- The uniform distribution on the linear orders of `α`, given as position maps. -/
noncomputable def ordDist : NDist (α ≃ Fin (Fintype.card α)) :=
  NDist.uniformOn Finset.univ (univ_ord_nonempty α)

/-- The expected number of strict records of `val` along a uniformly random order restricted to
`S` is at most `H_{|S|} ≤ 1 + ln (1 + |S|)`. -/
theorem ordDist_E_records (S : Finset α) (val : α → ℕ) :
    (ordDist α).toDist.E (fun e => ((recSet S (fun y => (e y : ℕ)) val).card : ℝ))
      ≤ 1 + Real.log (1 + S.card) := by
  rw [ordDist, NDist.uniformOn_toDist, Dist.uniformOn_E, Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card (α ≃ Fin (Fintype.card α)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨Fintype.equivFin α⟩
  rw [div_le_iff₀ hpos]
  calc _ ≤ (Fintype.card (α ≃ Fin (Fintype.card α)) : ℝ) * (harmonic S.card : ℝ) :=
        sum_card_recSet_le S val
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log' _) hpos.le

end Records

/-- Concavity of the logarithm: `∑ u, ln (1 + s u) ≤ n ln (1 + m / n)` when `∑ u, s u ≤ m`.
For `n = 0` both sides are zero. -/
theorem sum_log_le {n : ℕ} (s : Fin n → ℕ) (m : ℕ) (hm : ∑ u, s u ≤ m) :
    ∑ u, Real.log (1 + (s u : ℝ)) ≤ n * Real.log (1 + (m : ℝ) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := 1 + (m : ℝ) / n with hc
  have hcpos : 0 < c := by positivity
  have hsum : (∑ u, (s u : ℝ)) ≤ m := by exact_mod_cast hm
  have h1 : ∀ u, Real.log (1 + (s u : ℝ)) ≤ Real.log c + ((1 + (s u : ℝ)) / c - 1) := by
    intro u
    have hpos : (0 : ℝ) < 1 + (s u : ℝ) := by positivity
    have := Real.log_le_sub_one_of_pos (div_pos hpos hcpos)
    rw [Real.log_div hpos.ne' hcpos.ne'] at this
    linarith
  calc ∑ u, Real.log (1 + (s u : ℝ))
      ≤ ∑ u : Fin n, (Real.log c + ((1 + (s u : ℝ)) / c - 1)) :=
        Finset.sum_le_sum fun u _ => h1 u
    _ = n * Real.log c + ((n + ∑ u, (s u : ℝ)) / c - n) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ n * Real.log c + ((n + (m : ℝ)) / c - n) := by
        have : (n + ∑ u, (s u : ℝ)) / c ≤ (n + (m : ℝ)) / c :=
          div_le_div_of_nonneg_right (by linarith) hcpos.le
        linarith
    _ = n * Real.log c := by
        have : (n + (m : ℝ)) / c = n := by
          rw [hc]; field_simp
        linarith

end Repair

end GenSort
