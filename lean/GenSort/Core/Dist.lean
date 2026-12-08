import Mathlib

/-!
# Finite probability distributions

All randomness in the paper is finite, so probability is done with finite sums: a distribution
on a finite type is a nonnegative weight function with total weight one.  `NDist` is a
distribution given by natural-number weights; these are the ones a comparison algorithm can
sample from with one uniform draw (`Alg.sample` in `GenSort.Core.Sample`).
-/

noncomputable section

namespace GenSort

/-- A probability distribution on a finite type. -/
structure Dist (Ω : Type) [Fintype Ω] where
  /-- The probability of each point. -/
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

namespace Dist

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- Expectation. -/
def E (d : Dist Ω) (f : Ω → ℝ) : ℝ := ∑ x, d.w x * f x

open Classical in
/-- Probability of an event. -/
def P (d : Dist Ω) (p : Ω → Prop) : ℝ := d.E fun x => if p x then 1 else 0

theorem P_def (d : Dist Ω) (p : Ω → Prop) [DecidablePred p] :
    d.P p = ∑ x, if p x then d.w x else 0 := by
  simp only [P, E, mul_ite, mul_one, mul_zero]

theorem w_le_one (d : Dist Ω) (x : Ω) : d.w x ≤ 1 := by
  rw [← d.sum_one]
  exact Finset.single_le_sum (fun y _ => d.nonneg y) (Finset.mem_univ x)

theorem E_mono (d : Dist Ω) {f g : Ω → ℝ} (h : ∀ x, 0 < d.w x → f x ≤ g x) : d.E f ≤ d.E g := by
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h x h0) h0.le

theorem E_mono' (d : Dist Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : d.E f ≤ d.E g :=
  d.E_mono fun x _ => h x

theorem E_congr (d : Dist Ω) {f g : Ω → ℝ} (h : ∀ x, 0 < d.w x → f x = g x) : d.E f = d.E g :=
  le_antisymm (d.E_mono fun x hx => (h x hx).le) (d.E_mono fun x hx => (h x hx).ge)

@[simp] theorem E_const (d : Dist Ω) (c : ℝ) : d.E (fun _ => c) = c := by
  simp [E, ← Finset.sum_mul, d.sum_one]

theorem E_add (d : Dist Ω) (f g : Ω → ℝ) : d.E (fun x => f x + g x) = d.E f + d.E g := by
  simp [E, mul_add, Finset.sum_add_distrib]

theorem E_sub (d : Dist Ω) (f g : Ω → ℝ) : d.E (fun x => f x - g x) = d.E f - d.E g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

theorem E_const_mul (d : Dist Ω) (c : ℝ) (f : Ω → ℝ) : d.E (fun x => c * f x) = c * d.E f := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem E_mul_const (d : Dist Ω) (c : ℝ) (f : Ω → ℝ) : d.E (fun x => f x * c) = d.E f * c := by
  simp only [mul_comm _ c, E_const_mul]

theorem E_sum {ι : Type} (s : Finset ι) (d : Dist Ω) (f : ι → Ω → ℝ) :
    d.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, d.E (f i) := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_comm

theorem E_nonneg (d : Dist Ω) {f : Ω → ℝ} (h : ∀ x, 0 < d.w x → 0 ≤ f x) : 0 ≤ d.E f := by
  have := d.E_mono (f := fun _ => 0) (g := f) h
  simpa using this

theorem E_le_of_forall_le (d : Dist Ω) {f : Ω → ℝ} {c : ℝ} (h : ∀ x, 0 < d.w x → f x ≤ c) :
    d.E f ≤ c := by
  have := d.E_mono (f := f) (g := fun _ => c) h
  simpa using this

theorem P_nonneg (d : Dist Ω) (p : Ω → Prop) : 0 ≤ d.P p :=
  d.E_nonneg fun x _ => by split_ifs <;> norm_num

theorem P_le_one (d : Dist Ω) (p : Ω → Prop) : d.P p ≤ 1 :=
  d.E_le_of_forall_le fun x _ => by split_ifs <;> norm_num

theorem P_mono (d : Dist Ω) {p q : Ω → Prop} (h : ∀ x, 0 < d.w x → p x → q x) : d.P p ≤ d.P q :=
  d.E_mono fun x hx => by
    by_cases hp : p x
    · simp [hp, h x hx hp]
    · simp only [hp, ite_false]; split_ifs <;> norm_num

theorem P_or_le (d : Dist Ω) (p q : Ω → Prop) : d.P (fun x => p x ∨ q x) ≤ d.P p + d.P q := by
  unfold P
  rw [← E_add]
  refine d.E_mono' fun x => ?_
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

/-- Union bound over a finite index set. -/
theorem P_exists_le {ι : Type} (s : Finset ι) (d : Dist Ω) (p : ι → Ω → Prop) :
    d.P (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, d.P (p i) := by
  classical
  unfold P
  rw [← E_sum]
  refine d.E_mono' fun x => ?_
  by_cases h : ∃ i ∈ s, p i x
  · obtain ⟨i, hi, hpi⟩ := h
    simp only [show (∃ i ∈ s, p i x) from ⟨i, hi, hpi⟩, ite_true]
    calc (1 : ℝ) = if p i x then 1 else 0 := by simp [hpi]
      _ ≤ _ := Finset.single_le_sum (f := fun i => if p i x then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hi
  · simp only [h, ite_false]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

theorem P_not (d : Dist Ω) (p : Ω → Prop) : d.P (fun x => ¬ p x) = 1 - d.P p := by
  have h : d.P (fun x => ¬ p x) + d.P p = 1 := by
    unfold P
    rw [← E_add, ← d.E_const 1]
    exact d.E_congr fun x _ => by by_cases hp : p x <;> simp [hp]
  linarith

/-- Markov's inequality. -/
theorem markov (d : Dist Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    d.P (fun x => a ≤ f x) ≤ d.E f / a := by
  rw [le_div_iff₀ ha, P, ← E_mul_const]
  refine d.E_mono' fun x => ?_
  split_ifs with h
  · simpa using h
  · simpa using hf x

/-- Expectation of an indicator times a function is at most the expectation of the function. -/
theorem E_ite_le (d : Dist Ω) (p : Ω → Prop) [DecidablePred p] {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    d.E (fun x => if p x then f x else 0) ≤ d.E f :=
  d.E_mono' fun x => by split_ifs <;> simp [hf x]

/-! ### Constructions -/

open Classical in
/-- The uniform distribution on a nonempty finite set. -/
def uniformOn (s : Finset Ω) (hs : s.Nonempty) : Dist Ω where
  w x := if x ∈ s then 1 / (s.card : ℝ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [Finset.sum_ite_mem Finset.univ s, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

theorem uniformOn_E (s : Finset Ω) (hs : s.Nonempty) (f : Ω → ℝ) :
    (uniformOn s hs).E f = (∑ x ∈ s, f x) / s.card := by
  classical
  simp only [E, uniformOn, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem Finset.univ s, Finset.univ_inter, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem uniformOn_P (s : Finset Ω) (hs : s.Nonempty) (p : Ω → Prop) [DecidablePred p] :
    (uniformOn s hs).P p = ((s.filter p).card : ℝ) / s.card := by
  rw [P, uniformOn_E, Finset.card_filter]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

/-- The uniform distribution on a nonempty finite type. -/
def uniform [Nonempty Ω] : Dist Ω := uniformOn Finset.univ Finset.univ_nonempty

theorem uniform_E [Nonempty Ω] (f : Ω → ℝ) :
    (uniform : Dist Ω).E f = (∑ x, f x) / Fintype.card Ω := by
  simp [uniform, uniformOn_E]

open Classical in
/-- The point mass. -/
def dirac (a : Ω) : Dist Ω where
  w x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

@[simp] theorem dirac_E (a : Ω) (f : Ω → ℝ) : (dirac a).E f = f a := by
  classical
  simp [E, dirac]

/-- Product of two distributions. -/
def prod (d : Dist Ω) (d' : Dist Ω') : Dist (Ω × Ω') where
  w x := d.w x.1 * d'.w x.2
  nonneg x := mul_nonneg (d.nonneg _) (d'.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, d'.sum_one, d.sum_one]

/-- Fubini for a product of two distributions. -/
theorem prod_E (d : Dist Ω) (d' : Dist Ω') (f : Ω × Ω' → ℝ) :
    (d.prod d').E f = d.E fun x => d'.E fun y => f (x, y) := by
  simp only [E, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem prod_E' (d : Dist Ω) (d' : Dist Ω') (f : Ω × Ω' → ℝ) :
    (d.prod d').E f = d'.E fun y => d.E fun x => f (x, y) := by
  simp only [E, prod, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- Dependent composition: draw `x` from `d`, then `y` from `k x`. -/
def bind (d : Dist Ω) (k : Ω → Dist Ω') : Dist Ω' where
  w y := ∑ x, d.w x * (k x).w y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (d.nonneg _) ((k x).nonneg _)
  sum_one := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, (k _).sum_one, d.sum_one]

theorem bind_E (d : Dist Ω) (k : Ω → Dist Ω') (f : Ω' → ℝ) :
    (d.bind k).E f = d.E fun x => (k x).E f := by
  simp only [E, bind, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The joint distribution of `x ∼ d` and `y ∼ k x`. -/
def dprod (d : Dist Ω) (k : Ω → Dist Ω') : Dist (Ω × Ω') where
  w x := d.w x.1 * (k x.1).w x.2
  nonneg x := mul_nonneg (d.nonneg _) ((k _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, (k _).sum_one, d.sum_one]

theorem dprod_E (d : Dist Ω) (k : Ω → Dist Ω') (f : Ω × Ω' → ℝ) :
    (d.dprod k).E f = d.E fun x => (k x).E fun y => f (x, y) := by
  simp only [E, dprod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Image of a distribution under a map. -/
def map (f : Ω → Ω') (d : Dist Ω) : Dist Ω' := d.bind fun x => dirac (f x)

@[simp] theorem map_E (f : Ω → Ω') (d : Dist Ω) (g : Ω' → ℝ) :
    (d.map f).E g = d.E fun x => g (f x) := by
  simp [map, bind_E]

/-- Product of a finite family of distributions: independent coordinates. -/
def pi {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Dist Ω) : Dist (ι → Ω) where
  w e := ∏ i, (d i).w (e i)
  nonneg e := Finset.prod_nonneg fun i _ => (d i).nonneg _
  sum_one := by
    have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Ω)) (fun i x => (d i).w x)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp [(d _).sum_one]

/-- `N` independent draws from `d`. -/
def iid (d : Dist Ω) (N : ℕ) : Dist (Fin N → Ω) := pi fun _ => d

theorem pi_w {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Dist Ω) (e : ι → Ω) :
    (pi d).w e = ∏ i, (d i).w (e i) := rfl

theorem iid_w (d : Dist Ω) (N : ℕ) (e : Fin N → Ω) : (d.iid N).w e = ∏ i, d.w (e i) := rfl

/-- The expectation of a product of functions of separate coordinates factorizes. -/
theorem pi_E_prod {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Dist Ω) (f : ι → Ω → ℝ) :
    (pi d).E (fun e => ∏ i, f i (e i)) = ∏ i, (d i).E (f i) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Ω))
    (fun i x => (d i).w x * f i x)
  rw [Fintype.piFinset_univ] at h
  simp only [E, pi]
  rw [h]
  exact Finset.sum_congr rfl fun e _ => by rw [Finset.prod_mul_distrib]

/-- A function of one coordinate has the expectation it has under that coordinate's
distribution. -/
theorem pi_E_eval {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Dist Ω) (i : ι) (f : Ω → ℝ) :
    (pi d).E (fun e => f (e i)) = (d i).E f := by
  have h := pi_E_prod d (fun j x => if j = i then f x else 1)
  have h1 : ∀ e : ι → Ω, (∏ j, if j = i then f (e j) else 1) = f (e i) := fun e => by
    rw [Finset.prod_eq_single i] <;> simp +contextual
  have h2 : (∏ j, (d j).E fun x => if j = i then f x else 1) = (d i).E f := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp only [h1] at h
  rw [h, h2]

/-- Reindexing the coordinates of a product by a bijection. -/
theorem pi_E_comp_equiv {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (σ : ι' ≃ ι) (d : ι → Dist Ω)
    (f : (ι' → Ω) → ℝ) :
    (pi d).E (fun e => f (e ∘ σ)) = (pi fun i' => d (σ i')).E f := by
  simp only [E, pi]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) _ _ fun e => ?_
  have he : (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) e = e ∘ σ := by
    funext i; simp [Equiv.arrowCongr]
  rw [he]
  congr 1
  exact (Fintype.prod_equiv σ _ _ fun i' => rfl).symm

/-- Independent identically distributed draws are exchangeable. -/
theorem iid_E_perm (d : Dist Ω) (N : ℕ) (σ : Equiv.Perm (Fin N)) (f : (Fin N → Ω) → ℝ) :
    (d.iid N).E (fun e => f (e ∘ σ)) = (d.iid N).E f :=
  pi_E_comp_equiv σ (fun _ => d) f

/-- Splitting off the last of `N + 1` independent draws. -/
theorem iid_succ_E (d : Dist Ω) (N : ℕ) (f : (Fin (N + 1) → Ω) → ℝ) :
    (d.iid (N + 1)).E f = (d.iid N).E fun e => d.E fun x => f (Fin.snoc e x) := by
  simp only [E, iid, pi, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (N + 1) => Ω) _ _ fun p => ?_).symm
  obtain ⟨x, e⟩ := p
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

end Dist

/-! ### Distributions with natural-number weights -/

/-- A distribution given by natural-number weights with positive total. -/
structure NDist (Ω : Type) [Fintype Ω] where
  /-- The weight of each point; probabilities are proportional to the weights. -/
  w : Ω → ℕ
  pos : 0 < ∑ x, w x

namespace NDist

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- The total weight. -/
def total (d : NDist Ω) : ℕ := ∑ x, d.w x

theorem total_pos (d : NDist Ω) : 0 < d.total := d.pos

/-- The probability distribution proportional to the weights. -/
def toDist (d : NDist Ω) : Dist Ω where
  w x := (d.w x : ℝ) / d.total
  nonneg x := by positivity
  sum_one := by
    have h : ((d.total : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.total_pos.ne'
    rw [← Finset.sum_div, div_eq_one_iff_eq h, total]
    push_cast; rfl

theorem toDist_w (d : NDist Ω) (x : Ω) : d.toDist.w x = (d.w x : ℝ) / d.total := rfl

open Classical in
/-- Uniform natural weights on a nonempty finite set. -/
def uniformOn (s : Finset Ω) (hs : s.Nonempty) : NDist Ω where
  w x := if x ∈ s then 1 else 0
  pos := by
    rw [Finset.sum_ite_mem Finset.univ s, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    exact hs.card_pos

theorem uniformOn_toDist (s : Finset Ω) (hs : s.Nonempty) :
    (uniformOn s hs).toDist = Dist.uniformOn s hs := by
  classical
  have ht : (uniformOn s hs).total = s.card := by
    simp only [total, uniformOn]
    rw [Finset.sum_ite_mem Finset.univ s, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have : (uniformOn s hs).toDist.w = (Dist.uniformOn s hs).w := by
    funext x
    rw [toDist_w, ht]
    simp only [uniformOn, Dist.uniformOn]
    split_ifs <;> simp
  cases h1 : (uniformOn s hs).toDist
  cases h2 : Dist.uniformOn s hs
  simp_all

/-- Product of a finite family of natural-weight distributions. -/
def pi {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → NDist Ω) : NDist (ι → Ω) where
  w e := ∏ i, (d i).w (e i)
  pos := by
    have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Ω)) (fun i x => (d i).w x)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_pos fun i _ => (d i).pos

theorem pi_total {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → NDist Ω) : (pi d).total = ∏ i, (d i).total := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Ω)) (fun i x => (d i).w x)
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem pi_toDist {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → NDist Ω) :
    (pi d).toDist = Dist.pi fun i => (d i).toDist := by
  have : (pi d).toDist.w = (Dist.pi fun i => (d i).toDist).w := by
    funext e
    rw [toDist_w, pi_total, Dist.pi_w]
    simp only [toDist_w, pi]
    push_cast
    rw [Finset.prod_div_distrib]
  cases h1 : (pi d).toDist
  cases h2 : Dist.pi fun i => (d i).toDist
  simp_all

/-- `N` independent draws. -/
def iid (d : NDist Ω) (N : ℕ) : NDist (Fin N → Ω) := pi fun _ => d

theorem iid_toDist (d : NDist Ω) (N : ℕ) : (d.iid N).toDist = d.toDist.iid N := pi_toDist _

end NDist

end GenSort
