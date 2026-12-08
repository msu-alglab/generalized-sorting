import GenSort.Learner.Validate.Heavy2

/-!
# The validation scheme: ideally marked groups that are not marked (Lemma 6.1 (c))

A positive cell of class `i` whose group is ideally marked but not marked is of the first kind
(`VSys.Bad1`: negative representative) or of the second kind for one of the `h` deployed peers of
its owner (`VSys.Bad2`), by `bad_of_unmarked`.  `kind1` and `kind2` bound the expected numbers,
and `validate_heavy` adds them up: `(h + 1) f_i K_i / (m_i + 1)`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

/-- The two kinds of positive cells whose group is ideally marked but not marked. -/
theorem bad_of_unmarked {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj)
    (o : Fin n → Fin n → Bool) (i : Fin sys.K) (b : sys.Idx → Cell n) (dp : Nd → ℕ) {h : ℕ}
    (δ : Fin n → Fin h → Option Grp) {c : Cell n} (hc : c ∈ sys.F i)
    (hpos : cellPos o c = true) (hid : sys.ideal o (sys.grp i c))
    (hm : sys.mark o (sys.rep1 o o b) dp δ (sys.grp i c) = false) :
    sys.Bad1 o i c (depth (sys.A1 o o b i)) ∨
      ∃ j, sys.Bad2 o (sys.rep1 o o b) i c dp (δ (sys.own (sys.grp i c)) j) := by
  -- an ideally marked group has a nonempty list, hence a representative
  obtain ⟨ν0, hν0, _⟩ := id hid
  obtain ⟨ν, hν⟩ := sys.rep1_isSome o o b (g := sys.grp i c) ⟨ν0, hν0⟩
  have hfirst : sys.first (depth (sys.A1 o o b i)) (sys.S (sys.grp i c)) = some ν := by
    have h1 := hν
    unfold rep1 at h1
    rwa [hWF.grp_cls i c hc] at h1
  by_cases hlab : sys.posV o (sys.own (sys.grp i c)) ν = true
  · right
    rw [mark_eq_false] at hm
    by_contra hcon
    refine hm ⟨ν, hν, fun j ν' hν' hneg => ?_⟩
    by_contra hnb
    exact hcon ⟨j, hpos, ν, ν', hν, hν', hlab, hneg, hnb⟩
  · left
    exact ⟨hpos, hc, hid, ν, hfirst, by simpa using hlab⟩

/-- The pointwise bound: the number of positive cells of class `i` whose group is ideally marked
but not marked is at most the number of cells of the first kind plus, for every deployed peer,
the number of cells of the second kind. -/
theorem heavy_point {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (o : Fin n → Fin n → Bool)
    (i : Fin sys.K) (b : sys.Idx → Cell n) (dp : Nd → ℕ) {h : ℕ}
    (δ : Fin n → Fin h → Option Grp) (T : Finset (Cell n))
    (hT : ∀ c ∈ T, c ∈ sys.F i ∧ cellPos o c = true ∧ sys.ideal o (sys.grp i c) ∧
      sys.mark o (sys.rep1 o o b) dp δ (sys.grp i c) = false) :
    (T.card : ℝ) ≤ ∑ c ∈ sys.F i, (indP (sys.Bad1 o i c (depth (sys.A1 o o b i)))
      + ∑ j : Fin h, indP (sys.Bad2 o (sys.rep1 o o b) i c dp (δ (sys.own (sys.grp i c)) j))) := by
  refine card_le_sum_of T (sys.F i) _ (fun c hc => (hT c hc).1) ?_ ?_
  · intro c _
    exact add_nonneg (indP_nonneg _) (Finset.sum_nonneg fun j _ => indP_nonneg _)
  · intro c hc
    obtain ⟨hcF, hpos, hid, hm⟩ := hT c hc
    have hs : (0 : ℝ) ≤ ∑ j : Fin h,
        indP (sys.Bad2 o (sys.rep1 o o b) i c dp (δ (sys.own (sys.grp i c)) j)) :=
      Finset.sum_nonneg fun j _ => indP_nonneg _
    rcases sys.bad_of_unmarked hWF o i b dp δ hcF hpos hid hm with h1 | ⟨j, hj⟩
    · rw [indP_of h1]
      linarith
    · have h0 := indP_nonneg (sys.Bad1 o i c (depth (sys.A1 o o b i)))
      have h2 : (1 : ℝ) ≤ ∑ j : Fin h,
          indP (sys.Bad2 o (sys.rep1 o o b) i c dp (δ (sys.own (sys.grp i c)) j)) := by
        calc (1 : ℝ) = indP (sys.Bad2 o (sys.rep1 o o b) i c dp (δ (sys.own (sys.grp i c)) j)) :=
              (indP_of hj).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun j => indP (sys.Bad2 o (sys.rep1 o o b) i c dp (δ (sys.own (sys.grp i c)) j)))
              (fun j _ => indP_nonneg _) (mem_univ j)
      linarith

/-- The expectation over the deployment of the pointwise bound. -/
theorem heavy_deploy (o : Fin n → Fin n → Bool) (i : Fin sys.K) (rep : Grp → Option Nd)
    (dp : Nd → ℕ) (h : ℕ) (X : Cell n → ℝ) :
    (sys.deployD h).E (fun δ => ∑ c ∈ sys.F i,
        (X c + ∑ j : Fin h, indP (sys.Bad2 o rep i c dp (δ (sys.own (sys.grp i c)) j))))
      = ∑ c ∈ sys.F i, X c + ∑ j : Fin h, ∑ c ∈ sys.F i,
          (sys.deployD h).P (fun δ => sys.Bad2 o rep i c dp (δ (sys.own (sys.grp i c)) j)) := by
  rw [Dist.E_sum]
  have h1 : ∀ c, (sys.deployD h).E (fun δ =>
        X c + ∑ j : Fin h, indP (sys.Bad2 o rep i c dp (δ (sys.own (sys.grp i c)) j)))
      = X c + ∑ j : Fin h,
          (sys.deployD h).P (fun δ => sys.Bad2 o rep i c dp (δ (sys.own (sys.grp i c)) j)) := by
    intro c
    rw [Dist.E_add, Dist.E_const, Dist.E_sum]
    rfl
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_add_distrib, Finset.sum_comm]

/-- **Lemma 6.1 (c)** at the level of the draws, for a count `N` that satisfies the pointwise
bound. -/
theorem heavy_dist {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj) (π : Equiv.Perm (Fin n))
    (i : Fin sys.K) (hne : (sys.F i).Nonempty) (h : ℕ) (N : (Grp → Bool) → ℝ)
    (hN : ∀ (b : sys.Idx → Cell n) (dp : Nd → ℕ) (δ : Fin n → Fin h → Option Grp),
      N (sys.mark (ord π) (sys.rep1 (ord π) (ord π) b) dp δ)
        ≤ ∑ c ∈ sys.F i, (indP (sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i)))
          + ∑ j : Fin h, indP (sys.Bad2 (ord π) (sys.rep1 (ord π) (ord π) b) i c dp
              (δ (sys.own (sys.grp i c)) j)))) :
    sys.batchD.E (fun b => sys.batch2D.E fun z => (sys.deployD h).E fun δ =>
        N (sys.mark (ord π) (sys.rep1 (ord π) (ord π) b)
          (depth (sys.A2 (ord π) (ord π) (sys.rep1 (ord π) (ord π) b) z)) δ))
      ≤ (h + 1) * (sys.F i).card * (sys.U i).card / (sys.m i + 1) := by
  set Q : ℝ := (sys.F i).card * (sys.U i).card / (sys.m i + 1) with hQ
  -- over the deployment and the second validation, for a fixed first validation
  have hmid : ∀ b : sys.Idx → Cell n,
      sys.batch2D.E (fun z => (sys.deployD h).E fun δ =>
        N (sys.mark (ord π) (sys.rep1 (ord π) (ord π) b)
          (depth (sys.A2 (ord π) (ord π) (sys.rep1 (ord π) (ord π) b) z)) δ))
      ≤ ∑ c ∈ sys.F i, indP (sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i)))
        + h * Q := by
    intro b
    have hin : ∀ z : sys.Idx → Cell n × (Fin n → Option Grp),
        (sys.deployD h).E (fun δ => N (sys.mark (ord π) (sys.rep1 (ord π) (ord π) b)
          (depth (sys.A2 (ord π) (ord π) (sys.rep1 (ord π) (ord π) b) z)) δ))
        ≤ ∑ c ∈ sys.F i, indP (sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i)))
          + ∑ j : Fin h, ∑ c ∈ sys.F i, (sys.deployD h).P (fun δ =>
              sys.Bad2 (ord π) (sys.rep1 (ord π) (ord π) b) i c
                (depth (sys.A2 (ord π) (ord π) (sys.rep1 (ord π) (ord π) b) z))
                (δ (sys.own (sys.grp i c)) j)) := by
      intro z
      rw [← sys.heavy_deploy (ord π) i (sys.rep1 (ord π) (ord π) b) _ h
        (fun c => indP (sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i))))]
      exact Dist.E_mono' _ fun δ => hN b _ δ
    refine (Dist.E_mono' _ hin).trans ?_
    rw [Dist.E_add, Dist.E_const, Dist.E_sum]
    have hj : ∀ j ∈ (univ : Finset (Fin h)), sys.batch2D.E (fun z => ∑ c ∈ sys.F i,
        (sys.deployD h).P (fun δ => sys.Bad2 (ord π) (sys.rep1 (ord π) (ord π) b) i c
          (depth (sys.A2 (ord π) (ord π) (sys.rep1 (ord π) (ord π) b) z))
          (δ (sys.own (sys.grp i c)) j))) ≤ Q := by
      intro j _
      rw [Dist.E_sum]
      exact sys.kind2 hWF π i hne _ (sys.repOK_rep1 (ord π) (ord π) b) h j
    have hsum := Finset.sum_le_sum hj
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  -- over the first validation
  refine (Dist.E_mono' _ hmid).trans ?_
  rw [Dist.E_add, Dist.E_const, Dist.E_sum]
  have h1 : ∑ c ∈ sys.F i, sys.batchD.E (fun b =>
      indP (sys.Bad1 (ord π) i c (depth (sys.A1 (ord π) (ord π) b i)))) ≤ Q :=
    sys.kind1 hWF π i hne
  have hfin : ((h : ℝ) + 1) * (sys.F i).card * (sys.U i).card / (sys.m i + 1) = Q + h * Q := by
    rw [hQ]
    ring
  rw [hfin]
  linarith

end VSys

open Classical in
/-- **Lemma 6.1 (c).**  For every class `i`, the expected number of positive cells whose group
is ideally marked but not marked is at most `(h + 1) f_i K_i / (m_i + 1)`. -/
theorem validate_heavy {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd]
    [DecidableEq Nd] (sys : VSys n Grp Nd) {adj : Fin n → Fin n → Prop} (hWF : sys.WF adj)
    (h : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin sys.K) :
    (validate sys h).E (ord π) (fun mk =>
        (((sys.B (ord π) i).filter fun c =>
          sys.ideal (ord π) (sys.grp i c) ∧ mk (sys.grp i c) = false).card : ℝ))
      ≤ (h + 1) * (sys.F i).card * (sys.U i).card / (sys.m i + 1) := by
  by_cases hne : (sys.F i).Nonempty
  · rw [validate_E]
    refine sys.heavy_dist hWF π i hne h (fun mk => (((sys.B (ord π) i).filter fun c =>
      sys.ideal (ord π) (sys.grp i c) ∧ mk (sys.grp i c) = false).card : ℝ)) fun b dp δ => ?_
    refine sys.heavy_point hWF (ord π) i b dp δ _ fun c hc => ?_
    rw [Finset.mem_filter, VSys.B, Finset.mem_filter] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩
  · -- an empty table has no positive cells
    have hF : sys.F i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : ∀ mk : Grp → Bool, (((sys.B (ord π) i).filter fun c =>
        sys.ideal (ord π) (sys.grp i c) ∧ mk (sys.grp i c) = false).card : ℝ) = 0 := by
      intro mk
      simp [VSys.B, hF]
    simp only [h0, Alg.E_const, hF, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul,
      zero_div, le_refl]

end GenSort
