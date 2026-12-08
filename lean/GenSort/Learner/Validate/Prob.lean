import GenSort.Core.Sample
import GenSort.Tools.Records

/-!
# General lemmas on `Dist`, `NDist` and `Alg` used by the validation scheme

Nothing here is specific to Section 6; the lemmas could be moved to `Core/` or `Tools/`.

* `Dist.ext_w`, supports of `pi`, `iid`, `prod`, `uniformOn`.
* `NDist.prod` with `NDist.prod_toDist`.
* `Alg.legal_sample_bind_supp`: legality only matters on the support of a draw.
* `Dist.pi_sigma_resample`: in a product indexed by `(a, k)`, `k < N a`, whose factors depend
  only on `a`, the block of `a` can be redrawn.
* `Dist.iid_succ_E'`: one more independent draw, as the last coordinate.
* `Dist.iid_unique_min_le`: among `h + 1` exchangeable draws, a fixed one is the unique strict
  minimum of the good ones with probability at most `1 / (h + 1)`.
-/

noncomputable section

namespace GenSort

open Finset

/-! ### Extensionality and supports -/

namespace Dist

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

theorem ext_w {d d' : Dist Ω} (h : d.w = d'.w) : d = d' := by
  cases d; cases d'; simp_all

theorem pi_w_pos {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Dist Ω} {e : ι → Ω}
    (h : 0 < (pi d).w e) (i : ι) : 0 < (d i).w (e i) := by
  by_contra hi
  have h0 : (d i).w (e i) = 0 := le_antisymm (not_lt.mp hi) ((d i).nonneg _)
  rw [pi_w, Finset.prod_eq_zero (Finset.mem_univ i) h0] at h
  exact lt_irrefl _ h

theorem iid_w_pos {d : Dist Ω} {N : ℕ} {e : Fin N → Ω} (h : 0 < (d.iid N).w e) (k : Fin N) :
    0 < d.w (e k) :=
  pi_w_pos (d := fun _ => d) h k

theorem prod_w_pos {d : Dist Ω} {d' : Dist Ω'} {x : Ω × Ω'} (h : 0 < (d.prod d').w x) :
    0 < d.w x.1 ∧ 0 < d'.w x.2 := by
  have h' : 0 < d.w x.1 * d'.w x.2 := h
  constructor
  · by_contra h1
    have h0 : d.w x.1 = 0 := le_antisymm (not_lt.mp h1) (d.nonneg _)
    rw [h0, zero_mul] at h'
    exact lt_irrefl _ h'
  · by_contra h1
    have h0 : d'.w x.2 = 0 := le_antisymm (not_lt.mp h1) (d'.nonneg _)
    rw [h0, mul_zero] at h'
    exact lt_irrefl _ h'

theorem uniformOn_w_pos {s : Finset Ω} {hs : s.Nonempty} {x : Ω}
    (h : 0 < (uniformOn s hs).w x) : x ∈ s := by
  classical
  by_contra hx
  simp [uniformOn, hx] at h

theorem P_congr (d : Dist Ω) {p q : Ω → Prop} (h : ∀ x, 0 < d.w x → (p x ↔ q x)) :
    d.P p = d.P q :=
  le_antisymm (d.P_mono fun x hx => (h x hx).1) (d.P_mono fun x hx => (h x hx).2)

theorem P_false (d : Dist Ω) : d.P (fun _ => False) = 0 := by
  classical
  rw [P_eq_E_ite]
  simp

/-- The expectation of a constant on an event. -/
theorem E_ite_const (d : Dist Ω) (p : Ω → Prop) [DecidablePred p] (c : ℝ) :
    d.E (fun x => if p x then c else 0) = c * d.P p := by
  rw [P_eq_E_ite, ← E_const_mul]
  refine E_congr _ fun x _ => ?_
  split_ifs <;> simp

/-- The probability of an event that depends on one coordinate of a product. -/
theorem pi_P_eval {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Dist Ω) (i : ι)
    (p : Ω → Prop) : (pi d).P (fun e => p (e i)) = (d i).P p := by
  classical
  rw [P_eq_E_ite, P_eq_E_ite]
  exact pi_E_eval d i fun x => if p x then 1 else 0

/-- One more independent draw, as the last coordinate. -/
theorem iid_succ_E' (d : Dist Ω) (M : ℕ) (F : Ω → (Fin M → Ω) → ℝ) :
    (d.iid (M + 1)).E (fun e => F (e (Fin.last M)) (fun k => e k.castSucc))
      = (d.iid M).E fun e => d.E fun x => F x e := by
  rw [iid_succ_E]
  refine E_congr _ fun e _ => E_congr _ fun x _ => ?_
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- The sum over a finite set of the expectations of `F c` is the size of the set times the
expectation of `F` at one more independent uniform element of the set. -/
theorem uniformOn_sum_iid (s : Finset Ω) (hs : s.Nonempty) (M : ℕ)
    (F : Ω → (Fin M → Ω) → ℝ) :
    ∑ c ∈ s, ((uniformOn s hs).iid M).E (fun e => F c e)
      = s.card * ((uniformOn s hs).iid (M + 1)).E
          (fun e => F (e (Fin.last M)) fun k => e k.castSucc) := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [iid_succ_E', ← E_sum, ← E_const_mul]
  refine E_congr _ fun e _ => ?_
  rw [uniformOn_E]
  field_simp

/-- The same for pairs whose first component is uniform on a finite set. -/
theorem uniformOn_prod_sum_iid (s : Finset Ω) (hs : s.Nonempty) (d' : Dist Ω') (M : ℕ)
    (F : Ω × Ω' → (Fin M → Ω × Ω') → ℝ) :
    ∑ c ∈ s, (((uniformOn s hs).prod d').iid M).E (fun e => d'.E fun y => F (c, y) e)
      = s.card * (((uniformOn s hs).prod d').iid (M + 1)).E
          (fun e => F (e (Fin.last M)) fun k => e k.castSucc) := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [iid_succ_E', ← E_sum, ← E_const_mul]
  refine E_congr _ fun e _ => ?_
  rw [prod_E, uniformOn_E]
  field_simp

end Dist

open Classical in
/-- The indicator of a proposition, as a real number. -/
def indP (p : Prop) : ℝ := if p then 1 else 0

theorem indP_nonneg (p : Prop) : 0 ≤ indP p := by
  unfold indP
  split_ifs <;> norm_num

theorem indP_of {p : Prop} (h : p) : indP p = 1 := by
  unfold indP
  rw [ite_eq_left h]

theorem indP_congr {p q : Prop} (h : p ↔ q) : indP p = indP q := by
  rw [propext h]

/-- The probability of an event is the expectation of its indicator. -/
theorem Dist.P_eq_E_indP {Ω : Type} [Fintype Ω] (d : Dist Ω) (p : Ω → Prop) :
    d.P p = d.E fun x => indP (p x) := rfl

/-- The size of a subset is at most a sum of nonnegative terms that are at least one on it. -/
theorem card_le_sum_of {ι : Type} (T s : Finset ι) (X : ι → ℝ) (hT : T ⊆ s)
    (h0 : ∀ c ∈ s, 0 ≤ X c) (h1 : ∀ c ∈ T, 1 ≤ X c) : (T.card : ℝ) ≤ ∑ c ∈ s, X c := by
  calc (T.card : ℝ) = ∑ _c ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ c ∈ T, X c := Finset.sum_le_sum h1
    _ ≤ ∑ c ∈ s, X c := Finset.sum_le_sum_of_subset_of_nonneg hT fun c hc _ => h0 c hc

/-! ### Products of two natural-weight distributions -/

namespace NDist

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- Product of two natural-weight distributions. -/
def prod (d : NDist Ω) (d' : NDist Ω') : NDist (Ω × Ω') where
  w x := d.w x.1 * d'.w x.2
  pos := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact Nat.mul_pos d.pos d'.pos

theorem prod_w (d : NDist Ω) (d' : NDist Ω') (x : Ω × Ω') :
    (d.prod d').w x = d.w x.1 * d'.w x.2 := rfl

theorem prod_total (d : NDist Ω) (d' : NDist Ω') : (d.prod d').total = d.total * d'.total := by
  simp only [total, prod, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem prod_toDist (d : NDist Ω) (d' : NDist Ω') :
    (d.prod d').toDist = d.toDist.prod d'.toDist := by
  refine Dist.ext_w ?_
  funext x
  rw [toDist_w, prod_total]
  simp only [prod, Dist.prod, toDist_w]
  push_cast
  rw [mul_div_mul_comm]

theorem pi_w_pos {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → NDist Ω} {e : ι → Ω}
    (h : 0 < (pi d).w e) (i : ι) : 0 < (d i).w (e i) := by
  by_contra hi
  have h0 : (d i).w (e i) = 0 := Nat.eq_zero_of_not_pos hi
  have h1 : (pi d).w e = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  omega

theorem iid_w_pos {d : NDist Ω} {N : ℕ} {e : Fin N → Ω} (h : 0 < (d.iid N).w e) (k : Fin N) :
    0 < d.w (e k) :=
  pi_w_pos (d := fun _ => d) h k

theorem prod_w_pos {d : NDist Ω} {d' : NDist Ω'} {x : Ω × Ω'} (h : 0 < (d.prod d').w x) :
    0 < d.w x.1 ∧ 0 < d'.w x.2 := by
  rw [prod_w] at h
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

theorem uniformOn_w_pos {s : Finset Ω} {hs : s.Nonempty} {x : Ω}
    (h : 0 < (uniformOn s hs).w x) : x ∈ s := by
  classical
  by_contra hx
  simp [uniformOn, hx] at h

end NDist

/-! ### Legality on the support of a draw -/

namespace Alg

variable {V α β : Type}

/-- After a draw, only the continuations at points of positive weight matter for legality. -/
theorem legal_sample_bind_supp [Fintype β] (d : NDist β) {adj : V → V → Prop}
    {f : β → Alg V α} (hf : ∀ b, 0 < d.w b → (f b).Legal adj) :
    (sample d >>= f).Legal adj := by
  simp only [sample, rand_bind, ret_bind, legal_rand]
  exact fun i => hf _ (d.locate_w_pos _)

theorem knowS_of_mem [DecidableEq V] {s : Finset (V × V)} (o : V → V → Bool) {x y : V}
    (h : (x, y) ∈ s) : knowS s o x y = o x y := by
  simp [knowS, h]

end Alg

/-! ### Redrawing one block of a product over a sigma type -/

namespace Dist

variable {Ω : Type} [Fintype Ω] {A : Type} [Fintype A] [DecidableEq A] {N : A → ℕ}

/-- Replace the entries of the block of `a` by `e`. -/
def overwrite (a : A) (e : Fin (N a) → Ω) (b : (Σ a, Fin (N a)) → Ω) : (Σ a, Fin (N a)) → Ω :=
  fun x => if h : x.1 = a then e (Fin.cast (congrArg N h) x.2) else b x

omit [Fintype Ω] [Fintype A] in
@[simp] theorem overwrite_same (a : A) (e : Fin (N a) → Ω) (b : (Σ a, Fin (N a)) → Ω)
    (k : Fin (N a)) : overwrite a e b ⟨a, k⟩ = e k := by
  simp [overwrite]

omit [Fintype Ω] [Fintype A] in
theorem overwrite_ne (a : A) (e : Fin (N a) → Ω) (b : (Σ a, Fin (N a)) → Ω) {a' : A}
    (h : a' ≠ a) (k : Fin (N a')) : overwrite a e b ⟨a', k⟩ = b ⟨a', k⟩ := by
  simp [overwrite, h]

theorem pi_sigma_w (D : A → Dist Ω) (b : (Σ a, Fin (N a)) → Ω) (a : A) :
    (pi fun x : Σ a, Fin (N a) => D x.1).w b
      = (∏ k, (D a).w (b ⟨a, k⟩)) * ∏ a' ∈ univ.erase a, ∏ k, (D a').w (b ⟨a', k⟩) := by
  rw [pi_w, Fintype.prod_sigma]
  exact (Finset.mul_prod_erase univ (fun a' => ∏ k, (D a').w (b ⟨a', k⟩)) (mem_univ a)).symm

/-- In a product indexed by `(a, k)`, `k < N a`, whose factors depend only on `a`, the block of
`a` can be redrawn independently without changing the distribution. -/
theorem pi_sigma_resample (D : A → Dist Ω) (a : A) (f : ((Σ a, Fin (N a)) → Ω) → ℝ) :
    (pi fun x : Σ a, Fin (N a) => D x.1).E f
      = (pi fun x : Σ a, Fin (N a) => D x.1).E fun b =>
          ((D a).iid (N a)).E fun e => f (overwrite a e b) := by
  classical
  -- exchange the block of `a` with the fresh block: a weight-preserving involution
  let Φ : ((Σ a, Fin (N a)) → Ω) × (Fin (N a) → Ω) → ((Σ a, Fin (N a)) → Ω) × (Fin (N a) → Ω) :=
    fun q => (overwrite a q.2 q.1, fun k => q.1 ⟨a, k⟩)
  have hΦ : Function.Involutive Φ := by
    rintro ⟨b, e⟩
    refine Prod.ext ?_ ?_
    · funext ⟨a', k⟩
      by_cases h : a' = a
      · subst h; simp [Φ]
      · simp [Φ, overwrite_ne _ _ _ h]
    · funext k; simp [Φ]
  have hw : ∀ b e, (pi fun x : Σ a, Fin (N a) => D x.1).w (overwrite a e b)
        * ((D a).iid (N a)).w (fun k => b ⟨a, k⟩)
      = (pi fun x : Σ a, Fin (N a) => D x.1).w b * ((D a).iid (N a)).w e := by
    intro b e
    rw [pi_sigma_w D _ a, pi_sigma_w D b a, iid_w, iid_w]
    have h1 : ∏ a' ∈ univ.erase a, ∏ k, (D a').w (overwrite a e b ⟨a', k⟩)
        = ∏ a' ∈ univ.erase a, ∏ k, (D a').w (b ⟨a', k⟩) :=
      Finset.prod_congr rfl fun a' ha' => by
        simp only [overwrite_ne a e b (Finset.ne_of_mem_erase ha')]
    rw [h1]
    simp only [overwrite_same]
    ring
  let G : ((Σ a, Fin (N a)) → Ω) × (Fin (N a) → Ω) → ℝ := fun q =>
    (pi fun x : Σ a, Fin (N a) => D x.1).w q.1 * ((D a).iid (N a)).w q.2 * f q.1
  have h1 : (pi fun x : Σ a, Fin (N a) => D x.1).E f = ∑ q, G q := by
    rw [Fintype.sum_prod_type]
    simp only [E, G]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ((D a).iid (N a)).sum_one, mul_one]
  have h2 : ((pi fun x : Σ a, Fin (N a) => D x.1).E fun b =>
      ((D a).iid (N a)).E fun e => f (overwrite a e b)) = ∑ q, G (Φ q) := by
    rw [Fintype.sum_prod_type]
    simp only [E, G, Φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hw b e]
    ring
  rw [h1, h2]
  exact (Equiv.sum_comp hΦ.toPerm G).symm

/-- A function of the block of `a` alone sees `N a` independent draws from `D a`. -/
theorem pi_sigma_block_E (D : A → Dist Ω) (a : A) (φ : (Fin (N a) → Ω) → ℝ) :
    (pi fun x : Σ a, Fin (N a) => D x.1).E (fun b => φ fun k => b ⟨a, k⟩)
      = ((D a).iid (N a)).E φ := by
  rw [pi_sigma_resample D a]
  simp only [overwrite_same, E_const]

end Dist

/-! ### The unique strict minimum among exchangeable draws -/

namespace Dist

variable {Ω : Type} [Fintype Ω]

/-- Among `h + 1` independent draws from `d`, the probability that the first one is good and
is `R`-before every other good one is at most `1 / (h + 1)`, if `R` is asymmetric on good
points: the `h + 1` events (one per position) are disjoint and equally likely. -/
theorem iid_unique_min_le (d : Dist Ω) (h : ℕ) (good : Ω → Prop) (R : Ω → Ω → Prop)
    (hR : ∀ x y, good x → good y → R x y → ¬ R y x) :
    d.E (fun x => (d.iid h).P fun e => good x ∧ ∀ j, good (e j) → R x (e j))
      ≤ 1 / (h + 1) := by
  classical
  -- `Ψ k e`: the draw at position `k` is good and before every other good draw
  let Ψ : Fin (h + 1) → (Fin (h + 1) → Ω) → Prop := fun k e =>
    good (e k) ∧ ∀ j, j ≠ k → good (e j) → R (e k) (e j)
  let ψ : Fin (h + 1) → (Fin (h + 1) → Ω) → ℝ := fun k e => if Ψ k e then 1 else 0
  have h0 : d.E (fun x => (d.iid h).P fun e => good x ∧ ∀ j, good (e j) → R x (e j))
      = (d.iid (h + 1)).E (ψ 0) := by
    rw [iid_cons_E d h (ψ 0)]
    refine E_congr _ fun x _ => ?_
    rw [P_eq_E_ite]
    refine E_congr _ fun e _ => ?_
    have hiff : (good x ∧ ∀ j, good (e j) → R x (e j)) ↔ Ψ 0 (Fin.cons x e) := by
      simp only [Ψ, Fin.cons_zero]
      refine and_congr_right fun _ => ⟨fun hj j hj0 => ?_, fun hj j => ?_⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
        simpa using hj j'
      · simpa using hj j.succ (Fin.succ_ne_zero j)
    simp only [ψ, hiff]
  have hperm : ∀ k, (d.iid (h + 1)).E (ψ k) = (d.iid (h + 1)).E (ψ 0) := by
    intro k
    rw [← iid_E_perm d (h + 1) (Equiv.swap 0 k) (ψ 0)]
    refine E_congr _ fun e _ => ?_
    have hiff : Ψ k e ↔ Ψ 0 (e ∘ Equiv.swap 0 k) := by
      simp only [Ψ, Function.comp_apply, Equiv.swap_apply_left]
      refine and_congr_right fun _ => ⟨fun hj j hj0 => ?_, fun hj j hjk => ?_⟩
      · refine hj _ (fun hc => hj0 ?_)
        have := congrArg (Equiv.swap 0 k) hc
        simpa using this
      · have := hj (Equiv.swap 0 k j) (fun hc => hjk ?_)
        · simpa using this
        · have := congrArg (Equiv.swap 0 k) hc
          simpa using this
    simp only [ψ, hiff]
  have hcount : ∀ e : Fin (h + 1) → Ω, ∑ k, ψ k e ≤ 1 := by
    intro e
    simp only [ψ]
    rw [Finset.sum_boole]
    have hc : (univ.filter fun k => Ψ k e).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk l hl
      rw [Finset.mem_filter] at hk hl
      by_contra hkl
      exact hR _ _ hk.2.1 hl.2.1 (hk.2.2 l (Ne.symm hkl) hl.2.1) (hl.2.2 k hkl hk.2.1)
    exact_mod_cast hc
  have hsum : (h + 1 : ℝ) * (d.iid (h + 1)).E (ψ 0) ≤ 1 := by
    calc (h + 1 : ℝ) * (d.iid (h + 1)).E (ψ 0)
        = ∑ k : Fin (h + 1), (d.iid (h + 1)).E (ψ k) := by
          rw [Finset.sum_congr rfl fun k _ => hperm k]
          simp
      _ = (d.iid (h + 1)).E (fun e => ∑ k, ψ k e) := (E_sum _ _ _).symm
      _ ≤ 1 := E_le_of_forall_le _ fun e _ => hcount e
  rw [h0, le_div_iff₀ (by positivity)]
  linarith [hsum]

end Dist

end GenSort
