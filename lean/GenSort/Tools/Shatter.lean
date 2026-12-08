import GenSort.Core.Dist

/-!
# Fact 2.2 (Sauer–Shelah) and Fact 2.3 (linear dichotomies), in the forms used by the paper
-/

namespace GenSort

open Finset

/-- The number of subsets of `S` with at most `d` elements is `∑_{j ≤ d} C(|S|, j)`. -/
theorem card_filter_powerset_card_le {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (d : ℕ) :
    (S.powerset.filter fun T => T.card ≤ d).card = ∑ j ∈ range (d + 1), S.card.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (d + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.card_powersetCard j S]
    congr 1
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard, mem_range] at hj ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  · intro T hT
    have hT' := (mem_filter.mp (mem_coe.mp hT)).2
    exact mem_coe.mpr (mem_range.mpr (by omega))

/-- **Fact 2.2** (Sauer–Shelah), for traces.  If the family `𝒞` shatters no set of more than `d`
points, it has at most `∑_{j ≤ d} C(|S|, j)` distinct traces on any finite set `S`. -/
theorem card_traces_le {Ω : Type} [DecidableEq Ω] (𝒞 : Finset (Finset Ω)) (d : ℕ)
    (hd : ∀ T : Finset Ω, 𝒞.Shatters T → T.card ≤ d) (S : Finset Ω) :
    (𝒞.image fun C => C ∩ S).card ≤ ∑ j ∈ range (d + 1), S.card.choose j := by
  set 𝒜 := 𝒞.image fun C => C ∩ S with h𝒜
  calc 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ (S.powerset.filter fun T => T.card ≤ d).card := by
        -- a set shattered by the trace family lies in `S` and is shattered by `𝒞`
        refine Finset.card_le_card fun T hT => ?_
        rw [Finset.mem_shatterer] at hT
        have hTS : T ⊆ S := by
          obtain ⟨u, hu, hTu⟩ := hT (Finset.Subset.refl T)
          rw [h𝒜, Finset.mem_image] at hu
          obtain ⟨C, _, rfl⟩ := hu
          intro x hx
          rw [← hTu] at hx
          simp only [mem_inter] at hx
          exact hx.2.2
        rw [mem_filter, mem_powerset]
        refine ⟨hTS, hd T fun t ht => ?_⟩
        obtain ⟨u, hu, hTu⟩ := hT ht
        rw [h𝒜, Finset.mem_image] at hu
        obtain ⟨C, hC, rfl⟩ := hu
        refine ⟨C, hC, ?_⟩
        rw [← hTu]
        ext x
        simp only [mem_inter]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2, hTS h1⟩
        · rintro ⟨h1, h2, _⟩
          exact ⟨h1, h2⟩
    _ = _ := card_filter_powerset_card_le S d

/-- A family of sets of the form `{k : ⟨w, z_k⟩ > 0}` with `z_k ∈ ℝ^d` shatters no set of more
than `d` indices: more than `d` vectors satisfy a nontrivial linear relation `∑ c_k z_k = 0` with
some `c_k > 0`, and then the pattern "exactly the `k` with `c_k > 0`" is not realized. -/
theorem halfspace_shatters_card_le {κ : Type} [DecidableEq κ] {d : ℕ}
    (z : κ → Fin d → ℝ) (𝒞 : Finset (Finset κ))
    (h𝒞 : ∀ u ∈ 𝒞, ∃ w : Fin d → ℝ, ∀ k, k ∈ u ↔ 0 < ∑ i, w i * z k i)
    (T : Finset κ) (hT : 𝒞.Shatters T) : T.card ≤ d := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  -- the vectors `z k`, `k ∈ T`, are linearly dependent
  have hdep : ¬ LinearIndependent ℝ (fun k : T => z k) := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, k₁, hk₁⟩ := hdep
  -- without loss of generality some coefficient is positive
  obtain ⟨g, hg, k₀, hk₀⟩ : ∃ g : T → ℝ, ∑ k, g k • z k = 0 ∧ ∃ k₀, 0 < g k₀ := by
    rcases lt_or_gt_of_ne hk₁ with h | h
    · refine ⟨fun k => - g k, ?_, k₁, by simpa using h⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
    · exact ⟨g, hg, k₁, h⟩
  -- the pattern "positive coefficients"
  let t : Finset κ := (univ.filter fun k : T => 0 < g k).map (Function.Embedding.subtype _)
  have ht_mem : ∀ k : T, (k : κ) ∈ t ↔ 0 < g k := by
    intro k
    simp only [t, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨k', hk', hkk'⟩
      rwa [Subtype.ext hkk'] at hk'
    · intro hk
      exact ⟨k, hk, rfl⟩
  have ht : t ⊆ T := by
    intro k hk
    simp only [t, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply] at hk
    obtain ⟨k', _, rfl⟩ := hk
    exact k'.2
  obtain ⟨u, hu, hTu⟩ := hT ht
  obtain ⟨w, hw⟩ := h𝒞 u hu
  have hmem : ∀ k : T, (k : κ) ∈ u ↔ 0 < g k := by
    intro k
    rw [← ht_mem k, ← hTu, mem_inter]
    exact ⟨fun h => ⟨k.2, h⟩, fun h => h.2⟩
  -- `∑ g k * ⟨w, z k⟩ = ⟨w, ∑ g k • z k⟩ = 0`
  have hzero : ∑ k : T, g k * ∑ i, w i * z k i = 0 := by
    have h := congrArg (fun v : Fin d → ℝ => ∑ i, w i * v i) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] at h
    rw [← h]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  -- but every term is nonnegative and one is positive
  have hnn : ∀ k : T, 0 ≤ g k * ∑ i, w i * z k i := by
    intro k
    by_cases hk : 0 < g k
    · exact mul_nonneg hk.le ((hw k).mp ((hmem k).mpr hk)).le
    · have h1 : ¬ 0 < ∑ i, w i * z k i := fun h => hk ((hmem k).mp ((hw k).mpr h))
      nlinarith [not_lt.mp hk, not_lt.mp h1]
  have hpos : 0 < g k₀ * ∑ i, w i * z k₀ i :=
    mul_pos hk₀ ((hw k₀).mp ((hmem k₀).mpr hk₀))
  have hsum : 0 < ∑ k : T, g k * ∑ i, w i * z k i :=
    lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun k : T => g k * ∑ i, w i * z k i) (fun k _ => hnn k)
        (Finset.mem_univ k₀))
  linarith

/-- **Fact 2.3** (homogeneous linear dichotomies), in the form used: for vectors
`z_k ∈ ℝ^d`, `k ∈ κ`, the number of sets `{k : ⟨w, z_k⟩ > 0}` realized by vectors `w ∈ ℝ^d` is at
most `∑_{j ≤ d} C(|κ|, j)`.  (The paper states Cover's sharper count `2 ∑_{j<d} C(N-1, j)` for
sign vectors without zeros; only the bound `∑_{j ≤ d} C(N, j)` is used.) -/
theorem halfspace_patterns_ncard_le {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (z : κ → Fin d → ℝ) :
    {T : Finset κ | ∃ w : Fin d → ℝ, ∀ k, k ∈ T ↔ 0 < ∑ i, w i * z k i}.ncard
      ≤ ∑ j ∈ range (d + 1), (Fintype.card κ).choose j := by
  classical
  let 𝒞 : Finset (Finset κ) :=
    univ.filter fun T => ∃ w : Fin d → ℝ, ∀ k, k ∈ T ↔ 0 < ∑ i, w i * z k i
  have h𝒞 : ∀ u ∈ 𝒞, ∃ w : Fin d → ℝ, ∀ k, k ∈ u ↔ 0 < ∑ i, w i * z k i := fun u hu => by
    simpa only [𝒞, mem_filter, mem_univ, true_and] using hu
  have hset : {T : Finset κ | ∃ w : Fin d → ℝ, ∀ k, k ∈ T ↔ 0 < ∑ i, w i * z k i}
      = (𝒞 : Set (Finset κ)) := by
    ext T
    simp only [Set.mem_ofPred_eq, 𝒞, coe_filter, mem_univ, true_and]
  rw [hset, Set.ncard_coe_finset]
  have h := card_traces_le 𝒞 d (halfspace_shatters_card_le z 𝒞 h𝒞) univ
  simpa only [inter_univ, image_id', card_univ] using h

end GenSort
