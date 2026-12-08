import GenSort.Tools.Deviation
import GenSort.Tools.Records

/-!
# General lemmas on finite distributions for Lemma 5.2

* `Miss.pi_sum_E`: Fubini for a product distribution over a sum of two index types.
* `Miss.iid_E_split`, `Miss.iid_P_split_le`: conditioning independent draws on the coordinates in
  a set `I` of indices.
* `Miss.cond_deviation`: Lemma 2.4 (`uniform_deviation`) for a family of sets that depends on the
  sample through the coordinates in `I`, tested on the other coordinates.
* `Miss.iid_uniformOn_mem`: the support of independent uniform draws from a finite set.

Nothing here mentions tables; these lemmas could move to `Core/Dist.lean`.
-/

noncomputable section

namespace GenSort

namespace Miss

variable {Ω : Type} [Fintype Ω]

/-- Two events with equivalent predicates have the same probability. -/
theorem P_congr (d : Dist Ω) {p q : Ω → Prop} (h : ∀ x, p x ↔ q x) : d.P p = d.P q := by
  have : p = q := funext fun x => propext (h x)
  rw [this]

/-- The probability of an impossible event is zero. -/
theorem P_eq_zero (d : Dist Ω) {p : Ω → Prop} (h : ∀ x, ¬ p x) : d.P p = 0 := by
  classical
  rw [Dist.P_eq_E_ite]
  simp [h]

/-- A distribution lives on a nonempty type. -/
theorem nonempty_of_dist (d : Dist Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := d.sum_one
  simp at this

/-- Fubini for a product over a sum of two index types. -/
theorem pi_sum_E {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (d : ι ⊕ κ → Dist Ω) (f : (ι ⊕ κ → Ω) → ℝ) :
    (Dist.pi d).E f = (Dist.pi fun i => d (Sum.inl i)).E fun a =>
      (Dist.pi fun k => d (Sum.inr k)).E fun b => f (Sum.elim a b) := by
  simp only [Dist.E, Dist.pi, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ Ω) _ _ fun e => ?_
  rw [Fintype.prod_sum_type]
  have he : Sum.elim (fun i => e (Sum.inl i)) (fun k => e (Sum.inr k)) = e := by
    funext s
    cases s <;> rfl
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_def, he]
  ring

/-! ### Splitting the indices `Fin N` into a set `I` and its complement -/

/-- The indices outside `I`, numbered by `Fin (N - |I|)`. -/
def complEquiv {N : ℕ} (I : Finset (Fin N)) : {k : Fin N // k ∉ I} ≃ Fin (N - I.card) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun k => k ∈ I), Fintype.card_fin, Fintype.card_coe])

/-- `Fin N` as the sum of the indices in `I` and of `N - |I|` numbered indices outside `I`. -/
def splitEquiv {N : ℕ} (I : Finset (Fin N)) : {k : Fin N // k ∈ I} ⊕ Fin (N - I.card) ≃ Fin N :=
  (Equiv.sumCongr (Equiv.refl _) (complEquiv I).symm).trans (Equiv.sumCompl fun k => k ∈ I)

theorem splitEquiv_inl {N : ℕ} (I : Finset (Fin N)) (a : {k : Fin N // k ∈ I}) :
    splitEquiv I (Sum.inl a) = a.1 := rfl

theorem splitEquiv_inr {N : ℕ} (I : Finset (Fin N)) (b : Fin (N - I.card)) :
    splitEquiv I (Sum.inr b) = ((complEquiv I).symm b).1 := rfl

theorem splitEquiv_inr_notMem {N : ℕ} (I : Finset (Fin N)) (b : Fin (N - I.card)) :
    splitEquiv I (Sum.inr b) ∉ I := ((complEquiv I).symm b).2

theorem splitEquiv_symm_of_mem {N : ℕ} (I : Finset (Fin N)) {k : Fin N} (hk : k ∈ I) :
    (splitEquiv I).symm k = Sum.inl ⟨k, hk⟩ := by
  rw [Equiv.symm_apply_eq, splitEquiv_inl]

theorem splitEquiv_symm_of_notMem {N : ℕ} (I : Finset (Fin N)) {k : Fin N} (hk : k ∉ I) :
    (splitEquiv I).symm k = Sum.inr (complEquiv I ⟨k, hk⟩) := by
  rw [Equiv.symm_apply_eq, splitEquiv_inr, Equiv.symm_apply_apply]

/-- The sample that is `a` on the indices in `I` and `b` on the numbered indices outside `I`. -/
def merge {N : ℕ} (I : Finset (Fin N)) (a : {k : Fin N // k ∈ I} → Ω)
    (b : Fin (N - I.card) → Ω) : Fin N → Ω :=
  fun k => Sum.elim a b ((splitEquiv I).symm k)

omit [Fintype Ω] in
theorem merge_of_mem {N : ℕ} (I : Finset (Fin N)) (a : {k : Fin N // k ∈ I} → Ω)
    (b : Fin (N - I.card) → Ω) {k : Fin N} (hk : k ∈ I) : merge I a b k = a ⟨k, hk⟩ := by
  rw [merge, splitEquiv_symm_of_mem I hk, Sum.elim_inl]

omit [Fintype Ω] in
theorem merge_of_notMem {N : ℕ} (I : Finset (Fin N)) (a : {k : Fin N // k ∈ I} → Ω)
    (b : Fin (N - I.card) → Ω) {k : Fin N} (hk : k ∉ I) :
    merge I a b k = b (complEquiv I ⟨k, hk⟩) := by
  rw [merge, splitEquiv_symm_of_notMem I hk, Sum.elim_inr]

omit [Fintype Ω] in
theorem merge_inr {N : ℕ} (I : Finset (Fin N)) (a : {k : Fin N // k ∈ I} → Ω)
    (b : Fin (N - I.card) → Ω) (k' : Fin (N - I.card)) :
    merge I a b (splitEquiv I (Sum.inr k')) = b k' := by
  rw [merge, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Conditioning independent draws on the coordinates in `I`: draw the coordinates in `I`, then
the others. -/
theorem iid_E_split (d : Dist Ω) {N : ℕ} (I : Finset (Fin N)) (f : (Fin N → Ω) → ℝ) :
    (d.iid N).E f = (Dist.pi fun _ : {k : Fin N // k ∈ I} => d).E fun a =>
      (d.iid (N - I.card)).E fun b => f (merge I a b) := by
  have h := Dist.pi_E_comp_equiv (splitEquiv I) (fun _ : Fin N => d)
    (fun u : {k : Fin N // k ∈ I} ⊕ Fin (N - I.card) → Ω =>
      f (fun k => u ((splitEquiv I).symm k)))
  have h1 : (d.iid N).E f = (Dist.pi fun _ : Fin N => d).E (fun e =>
      f (fun k => (e ∘ splitEquiv I) ((splitEquiv I).symm k))) := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [h1, h, pi_sum_E]
  rfl

/-- If an event has probability at most `c` for every value of the coordinates in `I`, over the
other coordinates, then it has probability at most `c`. -/
theorem iid_P_split_le (d : Dist Ω) {N : ℕ} (I : Finset (Fin N)) (p : (Fin N → Ω) → Prop) (c : ℝ)
    (h : ∀ a : {k : Fin N // k ∈ I} → Ω, (d.iid (N - I.card)).P (fun b => p (merge I a b)) ≤ c) :
    (d.iid N).P p ≤ c := by
  unfold Dist.P at h ⊢
  rw [iid_E_split d I]
  exact Dist.E_le_of_forall_le _ fun a _ => h a

/-- **Lemma 2.4, conditioned on the coordinates in `I`.**  Let the family `𝒞 e` depend on the
sample `e` only through its coordinates in `I`, and let it have at most `Btr` traces on every set
of at most `2 (N - |I|)` points.  Then, except with probability `2 Btr e^{-(N - |I|) ξ² / 8}`, every
`C ∈ 𝒞 e` misses a fraction of the distribution at most `ξ` plus the fraction of the sample
points outside `I` that it misses. -/
theorem cond_deviation [DecidableEq Ω] (d : Dist Ω) {N : ℕ} (I : Finset (Fin N))
    (𝒞 : (Fin N → Ω) → Finset (Finset Ω))
    (h𝒞 : ∀ e e' : Fin N → Ω, (∀ i ∈ I, e i = e' i) → 𝒞 e = 𝒞 e')
    (ξ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hN : 2 ≤ ((N - I.card : ℕ) : ℝ) * ξ ^ 2) (Btr : ℝ)
    (hB : ∀ e, ∀ S : Finset Ω, S.card ≤ 2 * (N - I.card) →
      ((((𝒞 e).image fun C => C ∩ S).card : ℕ) : ℝ) ≤ Btr) :
    (d.iid N).P (fun e => ∃ C ∈ 𝒞 e, d.P (fun x => x ∉ C)
        > ({k | k ∉ I ∧ e k ∉ C}.ncard : ℝ) / ((N - I.card : ℕ) : ℝ) + ξ)
      ≤ 2 * Btr * Real.exp (-(((N - I.card : ℕ) : ℝ) * ξ ^ 2) / 8) := by
  classical
  refine iid_P_split_le d I _ _ fun a => ?_
  obtain ⟨x0⟩ := nonempty_of_dist d
  set e0 : Fin N → Ω := merge I a (fun _ => x0) with he0
  have hfam : ∀ b : Fin (N - I.card) → Ω, 𝒞 (merge I a b) = 𝒞 e0 := by
    intro b
    refine h𝒞 _ _ fun i hi => ?_
    rw [he0, merge_of_mem I a b hi, merge_of_mem I a _ hi]
  have hinj : Function.Injective fun k' : Fin (N - I.card) => splitEquiv I (Sum.inr k') :=
    fun k₁ k₂ h => Sum.inr_injective ((splitEquiv I).injective h)
  have hcnt : ∀ (b : Fin (N - I.card) → Ω) (C : Finset Ω),
      {k | k ∉ I ∧ merge I a b k ∉ C}.ncard = {k : Fin (N - I.card) | b k ∉ C}.ncard := by
    intro b C
    rw [← Set.ncard_image_of_injective {k : Fin (N - I.card) | b k ∉ C} hinj]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hk, hC⟩
      refine ⟨complEquiv I ⟨k, hk⟩, ?_, ?_⟩
      · rwa [merge_of_notMem I a b hk] at hC
      · rw [← splitEquiv_symm_of_notMem I hk, Equiv.apply_symm_apply]
    · rintro ⟨k', hk', rfl⟩
      refine ⟨splitEquiv_inr_notMem I k', ?_⟩
      rwa [merge_inr]
  have hdev := uniform_deviation d (𝒞 e0) (N - I.card) ξ hξ0 hξ1 hN Btr (hB e0)
  refine le_trans (le_of_eq (P_congr _ fun b => ?_)) hdev
  simp only [hfam, hcnt]

/-- Independent uniform draws from a finite set stay in the set. -/
theorem iid_uniformOn_mem {s : Finset Ω} (hs : s.Nonempty) {N : ℕ} {e : Fin N → Ω}
    (he : 0 < ((Dist.uniformOn s hs).iid N).w e) (j : Fin N) : e j ∈ s := by
  by_contra hj
  rw [Dist.iid_w] at he
  have h0 : (Dist.uniformOn s hs).w (e j) = 0 := by
    simp [Dist.uniformOn, hj]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at he
  exact lt_irrefl _ he

end Miss

end GenSort
