import GenSort.Repair.Count

/-!
# Theorem 8.1: Algorithm R

* `GenSort.repair_legal` (in `GenSort.Repair.Basic`): only adjacent vertices are compared.
* `GenSort.repair_spec`: on a prediction and a Hamiltonian order `π`, Algorithm R outputs `π` on
  every run and makes at most `2w + 4n + 5 ∑_u ln(1 + s_u) ≤ 2w + 4n + 5n ln(1 + m/n)`
  comparisons in expectation.
* `GenSort.theorem_8_1 : Theorem_8_1`.

The comparison count is the paper's: for fixed random orders the run makes at most
`2w + n + ∑_u (r1_u + 2 r2_u)` comparisons (`Repair.det_spec`), where `r1_u`, `r2_u` count strict
records along the random orders of `N_u` and of the pairs of `N_u`; the expected number of
strict records among `s` elements is at most `H_s ≤ 1 + ln(1 + s)` (`Repair.ordDist_E_records`).
-/

namespace GenSort

namespace Repair

variable {n : ℕ}

/-! ### Counting wrong edges and true predecessors -/

theorem card_filter_prod (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ u, (Finset.univ.filter fun x => P (u, x)).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

section Counts

variable {G : SimpleGraph (Fin n)} {p : Fin n → Fin n → Bool} {π : Equiv.Perm (Fin n)}

theorem numTruePred_eq (u : Fin n) : numTruePred G p π u = (Sset G p π u).card := by
  rw [numTruePred, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_Sset]

/-- Every element that can be removed from a set `T_u` is a wrong edge, and distinct removals
are distinct wrong edges. -/
theorem sum_wrong_le (hp : IsPrediction G p) :
    ∑ u, (Nset G p u \ Sset G p π u).card ≤ numWrong G p π := by
  classical
  have h1 : numWrong G p π = (Finset.univ.filter fun e : Fin n × Fin n =>
      G.Adj e.1 e.2 ∧ π e.1 < π e.2 ∧ p e.1 e.2 = false).card := by
    rw [numWrong, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  rw [h1, card_filter_prod]
  refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
  intro x hx
  rw [Finset.mem_sdiff] at hx
  have hN := mem_Nset.1 hx.1
  have hnlt : ¬ π x < π u := fun h => hx.2 (mem_Sset.2 ⟨hN.1, hN.2, h⟩)
  have hlt : π u < π x := lt_of_le_of_ne (not_lt.1 hnlt) fun h => hN.1.ne (π.injective h).symm
  have hpux : p u x = false := by
    rw [hp u x hN.1.symm, hN.2]; rfl
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hN.1.symm, hlt, hpux⟩

/-- `∑_u s_u ≤ m`: an edge `xu` with `x ≺ u` is counted at most once, in `S_u`. -/
theorem sum_numTruePred_le : ∑ u, numTruePred G p π u ≤ G.edgeSet.ncard := by
  classical
  have h1 : ∑ u, numTruePred G p π u = (Finset.univ.filter fun e : Fin n × Fin n =>
      G.Adj e.2 e.1 ∧ p e.2 e.1 = true ∧ π e.2 < π e.1).card := by
    rw [card_filter_prod]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [numTruePred_eq]
    congr 1
    ext x
    simp [mem_Sset]
  rw [h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun e : Fin n × Fin n => s(e.2, e.1)) ?_ ?_
    (Set.toFinite _)
  · intro e he
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    exact (SimpleGraph.mem_edgeSet G).2 he'.1
  · intro e he e' he' heq
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.2.2
    have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2.2.2
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact Prod.ext h5 h4
    · rw [h4, h5] at h2
      exact absurd h2 (lt_asymm h3)

theorem card_Pset_le (u : Fin n) : (Pset G p π u).card ≤ (Sset G p π u).card ^ 2 := by
  rw [Pset, sq, ← Finset.card_product]
  exact Finset.card_filter_le _ _

end Counts

/-! ### The run for fixed random orders -/

section Det

variable {G : SimpleGraph (Fin n)} {p : Fin n → Fin n → Bool} {π : Equiv.Perm (Fin n)}
  (k1 : Fin n → Fin n → ℕ) (k2 : Fin n → Fin n × Fin n → ℕ)

theorem budget_init_le (hp : IsPrediction G p) :
    budget G p π k1 k2 (init G p)
      ≤ 2 * numWrong G p π + n + ∑ u, (rec1 G p π k1 u).card
        + 2 * ∑ u, (rec2 G p π k2 u).card := by
  have h1 : bT G p π (init G p) ≤ numWrong G p π := sum_wrong_le hp
  have h2 : (Finset.univ \ (init G p).A).card = n := by simp [init]
  have h3 := bW_le_card (rec1 G p π k1) (fun x => (x, x)) (init G p)
  have h4 := bW_le_card (rec2 G p π k2) id (init G p)
  rw [budget, h2]
  omega

/-- For fixed random orders, on the true order: the output is `π`, and the number of
comparisons is at most `2w + n` plus the number of strict records (pairs counted twice). -/
theorem det_spec (hp : IsPrediction G p) (hπ : IsHamOrder G π) :
    output (runP (rstep G p k1 k2) (ord π) (fuel G p) (init G p)) = π ∧
    costP (rstep G p k1 k2) (ord π) (fuel G p) (init G p)
      ≤ 2 * numWrong G p π + n + ∑ u, (rec1 G p π k1 u).card
        + 2 * ∑ u, (rec2 G p π k2 u).card := by
  obtain ⟨hI, hnone, hcost⟩ :=
    run_true k1 k2 hp (fuel G p) (init G p) (inv_init G p π) le_rfl
  exact ⟨output_eq hp hπ hI (final_A k1 k2 hp hπ hI hnone),
    hcost.trans (budget_init_le k1 k2 hp)⟩

end Det

/-! ### Expectation over the random orders -/

theorem pi_E_sum_eval {Ω : Type} [Fintype Ω] (d : Fin n → Dist Ω) (f : Fin n → Ω → ℝ) :
    (Dist.pi d).E (fun e => ∑ u, f u (e u)) = ∑ u, (d u).E (f u) := by
  rw [Dist.E_sum]
  exact Finset.sum_congr rfl fun u _ => Dist.pi_E_eval d u (f u)

theorem cost_repair_eq (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)
    (o : Fin n → Fin n → Bool) :
    (repair G p).cost o
      = (Dist.pi fun _ : Fin n => (ordDist (Fin n)).toDist).E fun σ =>
          (Dist.pi fun _ : Fin n => (ordDist (Fin n × Fin n)).toDist).E fun τ =>
            (costP (rstep G p (fun u x => (σ u x : ℕ)) (fun u q => (τ u q : ℕ))) o
              (fuel G p) (init G p) : ℝ) := by
  unfold repair
  rw [Alg.cost_sample_bind, NDist.pi_toDist]
  congr 1
  funext σ
  rw [Alg.cost_sample_bind, NDist.pi_toDist]
  congr 1
  funext τ
  rw [Alg.cost_map, cost_runAlg]

section Expect

variable {G : SimpleGraph (Fin n)} {p : Fin n → Fin n → Bool} {π : Equiv.Perm (Fin n)}

/-- The expected number of singleton witnesses of `u` is at most `1 + ln(1 + s_u)`. -/
theorem E_rec1_le (u : Fin n) :
    (ordDist (Fin n)).toDist.E (fun e =>
        ((recSet (Sset G p π u) (fun x => (e x : ℕ)) (fun x => gam G p π (x, x))).card : ℝ))
      ≤ 1 + Real.log (1 + numTruePred G p π u) := by
  rw [numTruePred_eq]
  exact ordDist_E_records _ _

/-- The expected number of pair witnesses of `u` is at most `1 + 2 ln(1 + s_u)`. -/
theorem E_rec2_le (u : Fin n) :
    (ordDist (Fin n × Fin n)).toDist.E (fun e =>
        ((recSet (Pset G p π u) (fun q => (e q : ℕ)) (gam G p π)).card : ℝ))
      ≤ 1 + 2 * Real.log (1 + numTruePred G p π u) := by
  refine (ordDist_E_records _ _).trans ?_
  have h1 : (1 : ℝ) + ((Pset G p π u).card : ℝ) ≤ (1 + (numTruePred G p π u : ℝ)) ^ 2 := by
    have h2 : ((Pset G p π u).card : ℝ) ≤ ((Sset G p π u).card : ℝ) ^ 2 := by
      exact_mod_cast card_Pset_le (G := G) (p := p) (π := π) u
    rw [numTruePred_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Sset G p π u).card]
  have h3 : Real.log (1 + ((Pset G p π u).card : ℝ))
      ≤ Real.log ((1 + (numTruePred G p π u : ℝ)) ^ 2) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h3
  push_cast at h3
  linarith

theorem cost_repair_le (hp : IsPrediction G p) (hπ : IsHamOrder G π) :
    (repair G p).cost (ord π)
      ≤ 2 * numWrong G p π + 4 * n + 5 * ∑ u, Real.log (1 + numTruePred G p π u) := by
  rw [cost_repair_eq]
  set D1 := Dist.pi fun _ : Fin n => (ordDist (Fin n)).toDist with hD1
  set D2 := Dist.pi fun _ : Fin n => (ordDist (Fin n × Fin n)).toDist with hD2
  set r1 : Fin n → (Fin n ≃ Fin (Fintype.card (Fin n))) → ℝ := fun u e =>
    ((recSet (Sset G p π u) (fun x => (e x : ℕ)) (fun x => gam G p π (x, x))).card : ℝ) with hr1
  set r2 : Fin n → (Fin n × Fin n ≃ Fin (Fintype.card (Fin n × Fin n))) → ℝ := fun u e =>
    ((recSet (Pset G p π u) (fun q => (e q : ℕ)) (gam G p π)).card : ℝ) with hr2
  set c : ℝ := 2 * numWrong G p π + n with hc
  have hpt : ∀ (σ : Fin n → (Fin n ≃ Fin (Fintype.card (Fin n))))
      (τ : Fin n → (Fin n × Fin n ≃ Fin (Fintype.card (Fin n × Fin n)))),
      (costP (rstep G p (fun u x => (σ u x : ℕ)) (fun u q => (τ u q : ℕ)))
      (ord π) (fuel G p) (init G p) : ℝ)
        ≤ (c + ∑ u, r1 u (σ u)) + 2 * ∑ u, r2 u (τ u) := by
    intro σ τ
    have h := (det_spec (fun u x => (σ u x : ℕ)) (fun u q => (τ u q : ℕ)) hp hπ).2
    have h' : ((costP (rstep G p (fun u x => (σ u x : ℕ)) (fun u q => (τ u q : ℕ)))
        (ord π) (fuel G p) (init G p) : ℕ) : ℝ)
        ≤ ((2 * numWrong G p π + n
            + ∑ u, (rec1 G p π (fun u x => (σ u x : ℕ)) u).card
            + 2 * ∑ u, (rec2 G p π (fun u q => (τ u q : ℕ)) u).card : ℕ) : ℝ) := by
      exact_mod_cast h
    refine h'.trans (le_of_eq ?_)
    push_cast
    rfl
  have hinner : ∀ σ : Fin n → (Fin n ≃ Fin (Fintype.card (Fin n))), D2.E (fun τ => (c + ∑ u, r1 u (σ u)) + 2 * ∑ u, r2 u (τ u))
      = (c + ∑ u, r1 u (σ u)) + 2 * ∑ u, (ordDist (Fin n × Fin n)).toDist.E (r2 u) := by
    intro σ
    rw [Dist.E_add, Dist.E_const, Dist.E_const_mul, hD2, pi_E_sum_eval]
  have houter : D1.E (fun σ => (c + ∑ u, r1 u (σ u))
        + 2 * ∑ u, (ordDist (Fin n × Fin n)).toDist.E (r2 u))
      = (c + ∑ u, (ordDist (Fin n)).toDist.E (r1 u))
        + 2 * ∑ u, (ordDist (Fin n × Fin n)).toDist.E (r2 u) := by
    rw [Dist.E_add, Dist.E_const, Dist.E_add, Dist.E_const, hD1, pi_E_sum_eval]
  have h1 : ∑ u, (ordDist (Fin n)).toDist.E (r1 u)
      ≤ ∑ u : Fin n, (1 + Real.log (1 + numTruePred G p π u)) :=
    Finset.sum_le_sum fun u _ => E_rec1_le u
  have h2 : ∑ u, (ordDist (Fin n × Fin n)).toDist.E (r2 u)
      ≤ ∑ u : Fin n, (1 + 2 * Real.log (1 + numTruePred G p π u)) :=
    Finset.sum_le_sum fun u _ => E_rec2_le u
  have h3 : ∑ u : Fin n, (1 + Real.log (1 + (numTruePred G p π u : ℝ)))
      = n + ∑ u, Real.log (1 + (numTruePred G p π u : ℝ)) := by
    simp [Finset.sum_add_distrib]
  have h4 : ∑ u : Fin n, (1 + 2 * Real.log (1 + (numTruePred G p π u : ℝ)))
      = n + 2 * ∑ u, Real.log (1 + (numTruePred G p π u : ℝ)) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  calc D1.E (fun σ => D2.E fun τ =>
        (costP (rstep G p (fun u x => (σ u x : ℕ)) (fun u q => (τ u q : ℕ)))
          (ord π) (fuel G p) (init G p) : ℝ))
      ≤ D1.E (fun σ => D2.E fun τ => (c + ∑ u, r1 u (σ u)) + 2 * ∑ u, r2 u (τ u)) :=
        D1.E_mono' fun σ => D2.E_mono' fun τ => hpt σ τ
    _ = (c + ∑ u, (ordDist (Fin n)).toDist.E (r1 u))
        + 2 * ∑ u, (ordDist (Fin n × Fin n)).toDist.E (r2 u) := by
        simp only [hinner]
        exact houter
    _ ≤ _ := by
        rw [hc]
        linarith

end Expect

end Repair

open Repair in
/-- **Theorem 8.1** for `repair`: on a prediction `p` with `w` wrong edges and an order `π` in
which consecutive vertices are adjacent, Algorithm R outputs `π` on every run and makes at most
`2w + 4n + 5 ∑_u ln(1 + s_u) ≤ 2w + 4n + 5n ln(1 + m/n)` comparisons in expectation. -/
theorem repair_spec {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)
    (hp : IsPrediction G p) (π : Equiv.Perm (Fin n)) (hπ : IsHamOrder G π) :
    (∀ a ∈ (repair G p).outs (ord π), a = π) ∧
    (repair G p).cost (ord π)
      ≤ 2 * numWrong G p π + 4 * n + 5 * ∑ u, Real.log (1 + numTruePred G p π u) ∧
    (2 * numWrong G p π + 4 * n + 5 * ∑ u, Real.log (1 + numTruePred G p π u) : ℝ)
      ≤ 2 * numWrong G p π + 4 * n + 5 * n * Real.log (1 + (G.edgeSet.ncard : ℝ) / n) := by
  refine ⟨?_, cost_repair_le hp hπ, ?_⟩
  · intro a ha
    unfold repair at ha
    obtain ⟨σ, -, ha⟩ := (Alg.mem_outs_bind (ord π)).1 ha
    obtain ⟨τ, -, ha⟩ := (Alg.mem_outs_bind (ord π)).1 ha
    rw [Alg.outs_map, outs_runAlg, Set.image_singleton, Set.mem_singleton_iff] at ha
    rw [ha]
    exact (det_spec _ _ hp hπ).1
  · have h := sum_log_le (fun u => numTruePred G p π u) G.edgeSet.ncard sum_numTruePred_le
    nlinarith [h]

/-- **Theorem 8.1.** -/
theorem theorem_8_1 : Theorem_8_1 := fun _ G p hp =>
  ⟨repair G p, repair_legal G p, fun π hπ => repair_spec G p hp π hπ⟩

end GenSort
