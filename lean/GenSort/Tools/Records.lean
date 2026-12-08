import GenSort.Core.Dist

/-!
# Records of a batch

A batch is a tuple of independent uniform elements of a finite set `F`; its *records* are the
entries that lie in a subset `B`.  Given that there are at least `N` records, the first `N` are
independent and uniform on `B` (Section 4.2 of the paper).
-/

namespace GenSort

/-- The entries of a batch that lie in `B`, in order. -/
def recs {Ω : Type} [DecidableEq Ω] {m : ℕ} (c : Fin m → Ω) (B : Finset Ω) : List Ω :=
  (List.ofFn c).filter (· ∈ B)

/-- The first `N` records of a batch (padded with `default` if there are fewer). -/
def firstRecs {Ω : Type} [DecidableEq Ω] [Inhabited Ω] {m : ℕ} (c : Fin m → Ω) (B : Finset Ω)
    (N : ℕ) : Fin N → Ω :=
  fun j => (recs c B).getD j default

/-! ### Splitting off the first draw -/

/-- Splitting off the first of `N + 1` independent draws. -/
theorem Dist.iid_cons_E {Ω : Type} [Fintype Ω] (d : Dist Ω) (N : ℕ)
    (f : (Fin (N + 1) → Ω) → ℝ) :
    (d.iid (N + 1)).E f = d.E fun x => (d.iid N).E fun e => f (Fin.cons x e) := by
  simp only [Dist.E, Dist.iid, Dist.pi, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (N + 1) => Ω) _ _ fun p => ?_).symm
  obtain ⟨x, e⟩ := p
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- A function of no draws at all is a constant. -/
theorem Dist.iid_zero_E {Ω : Type} [Fintype Ω] (d : Dist Ω) (g : (Fin 0 → Ω) → ℝ)
    (r : Fin 0 → Ω) : (d.iid 0).E g = g r := by
  have h : (d.iid 0).E g = (d.iid 0).E fun _ => g r :=
    Dist.E_congr _ fun c _ => by rw [Subsingleton.elim c r]
  rw [h, Dist.E_const]

theorem recs_cons_of_mem {Ω : Type} [DecidableEq Ω] {m : ℕ} (x : Ω) (e : Fin m → Ω)
    (B : Finset Ω) (hx : x ∈ B) :
    recs (Fin.cons x e : Fin (m + 1) → Ω) B = x :: recs e B := by
  simp [recs, List.ofFn_succ, hx]

theorem recs_cons_of_notMem {Ω : Type} [DecidableEq Ω] {m : ℕ} (x : Ω) (e : Fin m → Ω)
    (B : Finset Ω) (hx : x ∉ B) :
    recs (Fin.cons x e : Fin (m + 1) → Ω) B = recs e B := by
  simp [recs, List.ofFn_succ, hx]

theorem firstRecs_cons_of_mem {Ω : Type} [DecidableEq Ω] [Inhabited Ω] {m : ℕ} (x : Ω)
    (e : Fin m → Ω) (B : Finset Ω) (hx : x ∈ B) (N : ℕ) :
    firstRecs (Fin.cons x e : Fin (m + 1) → Ω) B (N + 1) = Fin.cons x (firstRecs e B N) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [firstRecs, recs_cons_of_mem x e B hx]
  · simp [firstRecs, recs_cons_of_mem x e B hx]

theorem firstRecs_cons_of_notMem {Ω : Type} [DecidableEq Ω] [Inhabited Ω] {m : ℕ} (x : Ω)
    (e : Fin m → Ω) (B : Finset Ω) (hx : x ∉ B) (N : ℕ) :
    firstRecs (Fin.cons x e : Fin (m + 1) → Ω) B N = firstRecs e B N := by
  funext j
  simp [firstRecs, recs_cons_of_notMem x e B hx]

/-! ### One uniform draw from `F`, split by membership in `B` -/

/-- Restricting a uniform element of `F` to the subset `B` gives `|B|/|F|` times a uniform
element of `B`. -/
theorem uniformOn_E_ite_mem {Ω : Type} [Fintype Ω] [DecidableEq Ω] (F B : Finset Ω)
    (hF : F.Nonempty) (hB : B.Nonempty) (hBF : B ⊆ F) (h : Ω → ℝ) :
    (Dist.uniformOn F hF).E (fun x => if x ∈ B then h x else 0)
      = (B.card / F.card : ℝ) * (Dist.uniformOn B hB).E h := by
  rw [Dist.uniformOn_E, Dist.uniformOn_E, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBF]
  have hB0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hF0 : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  field_simp

/-- A uniform element of `F` is in `B` with probability `|B|/|F|`, and then it is uniform
on `B`. -/
theorem uniformOn_E_ite_mem_else {Ω : Type} [Fintype Ω] [DecidableEq Ω] (F B : Finset Ω)
    (hF : F.Nonempty) (hB : B.Nonempty) (hBF : B ⊆ F) (h : Ω → ℝ) (b : ℝ) :
    (Dist.uniformOn F hF).E (fun x => if x ∈ B then h x else b)
      = (B.card / F.card : ℝ) * (Dist.uniformOn B hB).E h
        + (1 - (B.card / F.card : ℝ)) * b := by
  have h1 : (Dist.uniformOn F hF).E (fun x => if x ∈ B then h x else b)
      = (Dist.uniformOn F hF).E (fun x => (if x ∈ B then (h x - b) else 0) + b) :=
    Dist.E_congr _ fun x _ => by split_ifs <;> ring
  rw [h1, Dist.E_add, Dist.E_const, uniformOn_E_ite_mem F B hF hB hBF (fun x => h x - b),
    Dist.E_sub, Dist.E_const]
  ring

/-! ### The first records -/

/-- The probability of an event with a decidable predicate, as an expectation. -/
theorem Dist.P_eq_E_ite {Ω : Type} [Fintype Ω] (d : Dist Ω) (p : Ω → Prop) [DecidablePred p] :
    d.P p = d.E fun x => if p x then 1 else 0 := by
  unfold Dist.P
  exact d.E_congr fun x _ => by split_ifs <;> rfl

/-- The case `N = 0` of `first_records_uniform`. -/
theorem first_records_uniform_zero {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Inhabited Ω]
    (F B : Finset Ω) (hF : F.Nonempty) (hB : B.Nonempty) (m : ℕ)
    (g : (Fin 0 → Ω) → ℝ) :
    ((Dist.uniformOn F hF).iid m).E
        (fun c => if 0 ≤ (recs c B).length then g (firstRecs c B 0) else 0)
      = ((Dist.uniformOn F hF).iid m).P (fun c => 0 ≤ (recs c B).length)
          * ((Dist.uniformOn B hB).iid 0).E g := by
  have h1 : ((Dist.uniformOn F hF).iid m).E
        (fun c => if 0 ≤ (recs c B).length then g (firstRecs c B 0) else 0)
      = ((Dist.uniformOn F hF).iid m).E (fun _ => g Fin.elim0) :=
    Dist.E_congr _ fun c _ => by
      rw [ite_eq_left (Nat.zero_le _), Subsingleton.elim (firstRecs c B 0) Fin.elim0]
  have h2 : ((Dist.uniformOn F hF).iid m).P (fun c => 0 ≤ (recs c B).length) = 1 := by
    rw [Dist.P_eq_E_ite]
    simp
  rw [h1, h2, Dist.E_const, Dist.iid_zero_E _ g Fin.elim0, one_mul]

/-- The recurrence behind `first_records_uniform`: split off the first entry of the batch.  With
probability `|B|/|F|` it is a record, uniform on `B`, and `N` more are needed among the other
entries; otherwise `N + 1` records are needed among the other entries. -/
theorem first_records_step {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Inhabited Ω]
    (F B : Finset Ω) (hF : F.Nonempty) (hB : B.Nonempty) (hBF : B ⊆ F) (m : ℕ)
    (IH : ∀ (N : ℕ) (g : (Fin N → Ω) → ℝ),
      ((Dist.uniformOn F hF).iid m).E
          (fun c => if N ≤ (recs c B).length then g (firstRecs c B N) else 0)
        = ((Dist.uniformOn F hF).iid m).P (fun c => N ≤ (recs c B).length)
            * ((Dist.uniformOn B hB).iid N).E g)
    (N : ℕ) (g : (Fin (N + 1) → Ω) → ℝ) :
    ((Dist.uniformOn F hF).iid (m + 1)).E
        (fun c => if N + 1 ≤ (recs c B).length then g (firstRecs c B (N + 1)) else 0)
      = ((B.card / F.card : ℝ)
            * ((Dist.uniformOn F hF).iid m).P (fun c => N ≤ (recs c B).length)
          + (1 - (B.card / F.card : ℝ))
            * ((Dist.uniformOn F hF).iid m).P (fun c => N + 1 ≤ (recs c B).length))
        * ((Dist.uniformOn B hB).iid (N + 1)).E g := by
  rw [Dist.iid_cons_E]
  -- the inner expectation, for a fixed first entry `x`
  have hinner : ∀ x : Ω,
      (((Dist.uniformOn F hF).iid m).E fun e =>
        if N + 1 ≤ (recs (Fin.cons x e : Fin (m + 1) → Ω) B).length
          then g (firstRecs (Fin.cons x e : Fin (m + 1) → Ω) B (N + 1)) else 0)
      = if x ∈ B then
          ((Dist.uniformOn F hF).iid m).P (fun c => N ≤ (recs c B).length)
            * ((Dist.uniformOn B hB).iid N).E (fun r => g (Fin.cons x r))
        else
          ((Dist.uniformOn F hF).iid m).P (fun c => N + 1 ≤ (recs c B).length)
            * ((Dist.uniformOn B hB).iid (N + 1)).E g := by
    intro x
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx, ← IH N (fun r => g (Fin.cons x r))]
      refine Dist.E_congr _ fun e _ => ?_
      rw [recs_cons_of_mem x e B hx, firstRecs_cons_of_mem x e B hx, List.length_cons]
      simp only [Nat.add_le_add_iff_right]
    · rw [ite_eq_right hx, ← IH (N + 1) g]
      refine Dist.E_congr _ fun e _ => ?_
      rw [recs_cons_of_notMem x e B hx, firstRecs_cons_of_notMem x e B hx]
  simp only [hinner]
  rw [uniformOn_E_ite_mem_else F B hF hB hBF, Dist.E_const_mul,
    ← Dist.iid_cons_E (Dist.uniformOn B hB) N g]
  ring

/-- Given that a batch of `m` independent uniform elements of `F` has at least `N` records
(entries in `B`), the first `N` records are independent and uniform on `B`. -/
theorem first_records_uniform {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Inhabited Ω]
    (F B : Finset Ω) (hF : F.Nonempty) (hB : B.Nonempty) (hBF : B ⊆ F) (m N : ℕ)
    (g : (Fin N → Ω) → ℝ) :
    ((Dist.uniformOn F hF).iid m).E
        (fun c => if N ≤ (recs c B).length then g (firstRecs c B N) else 0)
      = ((Dist.uniformOn F hF).iid m).P (fun c => N ≤ (recs c B).length)
          * ((Dist.uniformOn B hB).iid N).E g := by
  induction m generalizing N g with
  | zero =>
    cases N with
    | zero => exact first_records_uniform_zero F B hF hB 0 g
    | succ N =>
      have hlen : ∀ c : Fin 0 → Ω, ¬ (N + 1 ≤ (recs c B).length) := fun c => by
        simp [recs]
      have h2 : ((Dist.uniformOn F hF).iid 0).P (fun c => N + 1 ≤ (recs c B).length) = 0 := by
        rw [Dist.P_eq_E_ite]
        simp [hlen]
      rw [h2, zero_mul]
      simp [hlen]
  | succ m ih =>
    cases N with
    | zero => exact first_records_uniform_zero F B hF hB (m + 1) g
    | succ N =>
      -- the recurrence with `g = 1` computes the probability of at least `N + 1` records
      have hP : ((Dist.uniformOn F hF).iid (m + 1)).P (fun c => N + 1 ≤ (recs c B).length)
          = (B.card / F.card : ℝ)
              * ((Dist.uniformOn F hF).iid m).P (fun c => N ≤ (recs c B).length)
            + (1 - (B.card / F.card : ℝ))
              * ((Dist.uniformOn F hF).iid m).P (fun c => N + 1 ≤ (recs c B).length) := by
        have h := first_records_step F B hF hB hBF m ih N (fun _ => 1)
        rw [Dist.E_const, mul_one] at h
        rw [Dist.P_eq_E_ite]
        exact h
      rw [hP]
      exact first_records_step F B hF hB hBF m ih N g

end GenSort
