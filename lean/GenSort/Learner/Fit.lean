import GenSort.Learner.FitSpec
import GenSort.Tools.Deviation
import GenSort.Tools.Shatter
import GenSort.Tools.Chernoff

/-!
# The fit (Section 4.1, Lemma 4.1)

`fit live w` draws `C_fit · n` independent edges of `live` with probability proportional to `w`,
compares the sampled edges, and returns a position map that agrees with all sampled answers.

* `fit_legal`, `fit_cost`: only edges of `live` are compared, at most `C_fit · n` of them.
* `fit_err` (Lemma 4.1): the expected weight of the edges on which the fitted order is wrong is
  at most `2 ε_fit` times the total weight.
* `fit_spec`: the three together.

The proof of Lemma 4.1 follows the paper.  For a position map `σ` let `C_σ` (`rightSet`) be the
set of edges of `live` on which `σ` is right.

1. `rightFamily_shatters_card_le`: a set of edges shattered by the family `{C_σ}` has at most
   `n - 1` elements.
2. `rightFamily_traces_le`: hence the family has at most `(e M / (n - 1))^(n - 1)` traces on a
   set of at most `M` edges (Fact 2.2).
3. `fit_numeric`: `2 (2 e N / (n - 1))^(n - 1) e^{-N ε² / 8} ≤ ε` for `N = C_fit n`, `n ≥ 2`.
4. `fit_err`: Lemma 2.4 and the fact that the fitted order is right on every sampled edge.
-/

noncomputable section

namespace GenSort

open Finset

variable {n : ℕ}

/-! ### General lemmas about `Alg` and `Dist` -/

/-- A continuation of `Alg.sample` only has to be legal on the points of positive weight. -/
theorem Alg.legal_sample_bind_of_pos {V α β : Type} [Fintype β] (d : NDist β)
    {adj : V → V → Prop} {f : β → Alg V α} (hf : ∀ b, 0 < d.w b → (f b).Legal adj) :
    (Alg.sample d >>= f).Legal adj := by
  simp only [Alg.sample, Alg.rand_bind, Alg.ret_bind, Alg.legal_rand]
  intro i
  exact hf _ (d.locate_w_pos _)

/-- The expectation of an indicator is the probability, for any decidability instance. -/
theorem Dist.E_indicator {Ω : Type} [Fintype Ω] (d : Dist Ω) (p : Ω → Prop) [DecidablePred p] :
    d.E (fun x => if p x then (1 : ℝ) else 0) = d.P p := by
  unfold Dist.P
  exact d.E_congr fun x _ => by split_ifs <;> rfl

/-! ### The algorithm -/

/-- The sampling weights of the fit: `w` on `live` and zero elsewhere. -/
def fitWeights (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (h : 0 < ∑ e ∈ live, w e) : NDist (Fin n × Fin n) where
  w e := if e ∈ live then w e else 0
  pos := by
    rwa [Finset.sum_ite_mem Finset.univ live, Finset.univ_inter]

open Classical in
/-- A position map that agrees with the answers `ans` on the pairs of `s`, if there is one, and
the identity otherwise. -/
def fitChoose (s : Finset (Fin n × Fin n)) (ans : Fin n → Fin n → Bool) : Equiv.Perm (Fin n) :=
  if h : ∃ P : Equiv.Perm (Fin n), ∀ e ∈ s, decide (P e.1 < P e.2) = ans e.1 e.2 then h.choose
  else 1

/-- **The fit** (Section 4.1).  Draw `C_fit · n` independent edges of `live`, each with
probability proportional to `w`, compare them, and return a position map that agrees with all
sampled comparisons.  If `live` has no edge of positive weight, return the identity. -/
def fit (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ) :
    Alg (Fin n) (Equiv.Perm (Fin n)) :=
  if h : 0 < ∑ e ∈ live, w e then
    Alg.sample ((fitWeights live w h).iid (Cfit * n)) >>= fun es =>
      Alg.askSet (univ.image es) >>= fun ans =>
        pure (fitChoose (univ.image es) ans)
  else pure 1

/-! ### Basic properties -/

theorem fitWeights_total (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (h : 0 < ∑ e ∈ live, w e) : (fitWeights live w h).total = ∑ e ∈ live, w e := by
  simp only [NDist.total, fitWeights]
  rw [Finset.sum_ite_mem Finset.univ live, Finset.univ_inter]

/-- A sample of positive weight consists of edges of `live` (natural-number weights). -/
theorem mem_live_of_iid_w_pos (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (h : 0 < ∑ e ∈ live, w e) {N : ℕ} (es : Fin N → Fin n × Fin n)
    (hes : 0 < ((fitWeights live w h).iid N).w es) (k : Fin N) : es k ∈ live := by
  by_contra hk
  have h0 : (fitWeights live w h).w (es k) = 0 := by simp [fitWeights, hk]
  have h1 : ((fitWeights live w h).iid N).w es = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) h0
  omega

/-- A sample of positive probability consists of edges of `live`. -/
theorem mem_live_of_iid_toDist_w_pos (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (h : 0 < ∑ e ∈ live, w e) {N : ℕ} (es : Fin N → Fin n × Fin n)
    (hes : 0 < ((fitWeights live w h).toDist.iid N).w es) (k : Fin N) : es k ∈ live := by
  by_contra hk
  have h0 : (fitWeights live w h).toDist.w (es k) = 0 := by
    simp [NDist.toDist_w, fitWeights, hk]
  rw [Dist.iid_w, Finset.prod_eq_zero (Finset.mem_univ k) h0] at hes
  exact lt_irrefl _ hes

/-- When the answers come from `ord π`, the chosen position map is right on every pair of `s`. -/
theorem fitChoose_spec (π : Equiv.Perm (Fin n)) (s : Finset (Fin n × Fin n)) :
    ∀ e ∈ s, ord (fitChoose s (Alg.knowS s (ord π))) e.1 e.2 = ord π e.1 e.2 := by
  have hknow : ∀ e ∈ s, Alg.knowS s (ord π) e.1 e.2 = ord π e.1 e.2 := fun e he => by
    simp [Alg.knowS, he]
  have h : ∃ P : Equiv.Perm (Fin n), ∀ e ∈ s,
      decide (P e.1 < P e.2) = Alg.knowS s (ord π) e.1 e.2 :=
    ⟨π, fun e he => (hknow e he).symm⟩
  intro e he
  unfold fitChoose
  rw [dite_eq_left h]
  exact (h.choose_spec e he).trans (hknow e he)

/-- The fit only compares edges of `live`. -/
theorem fit_legal (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (adj : Fin n → Fin n → Prop) (h : ∀ e ∈ live, adj e.1 e.2) : (fit live w).Legal adj := by
  unfold fit
  split_ifs with hpos
  · refine Alg.legal_sample_bind_of_pos _ fun es hes => ?_
    refine Alg.legal_bind ((Alg.legal_askSet _).2 ?_) fun _ => trivial
    intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    exact h _ (mem_live_of_iid_w_pos live w hpos es hes k)
  · trivial

/-- The fit makes at most `C_fit · n` comparisons. -/
theorem fit_cost (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) : (fit live w).cost (ord π) ≤ Cfit * n := by
  unfold fit
  split_ifs with hpos
  · rw [Alg.cost_sample_bind]
    refine Dist.E_le_of_forall_le _ fun es _ => ?_
    rw [Alg.cost_askSet_bind]
    simp only [Alg.cost_pure, add_zero]
    have hc : (univ.image es).card ≤ Cfit * n :=
      Finset.card_image_le.trans (by simp)
    exact_mod_cast hc
  · simp only [Alg.cost_pure]
    positivity

/-! ### The sets `C_σ` and their shattering -/

/-- `C_σ`: the edges of `live` on which the position map `σ` is right. -/
def rightSet (live : Finset (Fin n × Fin n)) (π σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  live.filter fun e => ord σ e.1 e.2 = ord π e.1 e.2

/-- The family `{C_σ}`. -/
def rightFamily (live : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n × Fin n)) :=
  univ.image (rightSet live π)

/-- Along a walk all of whose steps go upwards in `σ`, the position does not decrease, and it
increases if the walk has at least one step. -/
theorem walk_le_of_darts_lt {G : SimpleGraph (Fin n)} (σ : Equiv.Perm (Fin n)) {u v : Fin n}
    (p : G.Walk u v) (h : ∀ d ∈ p.darts, σ d.fst < σ d.snd) :
    σ u ≤ σ v ∧ (0 < p.length → σ u < σ v) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have h1 : σ _ < σ _ := h ⟨(_, _), hadj⟩ (by simp)
    have h2 := (ih fun d hd => h d (by simp [hd])).1
    exact ⟨(h1.trans_le h2).le, fun _ => h1.trans_le h2⟩

/-- If `σ` is right on the edge `(a, b)` exactly when `a ≺ b`, then `σ` puts `a` before `b`. -/
theorem lt_of_right_iff_lt {π σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (hr : ord σ a b = ord π a b ↔ π a < π b) : σ a < σ b := by
  by_cases hπ : π a < π b
  · have h := hr.2 hπ
    simpa [ord, hπ] using h
  · have h := mt hr.1 hπ
    simpa [ord, hπ] using h

/-- If `σ` is right on the edge `(b, a)` exactly when `a ≺ b`, then `σ` puts `a` before `b`. -/
theorem lt_of_right_swap_iff_lt {π σ : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (hr : ord σ b a = ord π b a ↔ π a < π b) : σ a < σ b := by
  have hσne : σ a ≠ σ b := fun h => hab (σ.injective h)
  have hπne : π a ≠ π b := fun h => hab (π.injective h)
  have hnb : ¬ σ b < σ a := by
    by_cases hπ : π a < π b
    · have h := hr.2 hπ
      have hπ' : ¬ π b < π a := lt_asymm hπ
      simpa [ord, hπ'] using h
    · have h := mt hr.1 hπ
      have hπ' : π b < π a := lt_of_le_of_ne (not_lt.1 hπ) (Ne.symm hπne)
      simpa [ord, hπ'] using h
  exact lt_of_le_of_ne (not_lt.1 hnb) hσne

/-- A set of edges shattered by `{C_σ}` is a forest, so it has at most `n - 1` elements.

If it had `n` or more elements, the graph formed by its edges would contain a cycle.  Orient the
cycle cyclically.  Some `σ` is right exactly on the edges of the set whose cyclic orientation is
true; this `σ` orients the cycle cyclically, which is impossible. -/
theorem rightFamily_shatters_card_le (live : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hlt : ∀ e ∈ live, e.1 < e.2) (T : Finset (Fin n × Fin n))
    (hT : (rightFamily live π).Shatters T) : T.card ≤ n - 1 := by
  classical
  -- a shattered set consists of edges of `live`
  have hTlive : T ⊆ live := by
    obtain ⟨u, hu, hTu⟩ := hT (Finset.Subset.refl T)
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hu
    intro e he
    rw [← hTu] at he
    exact (Finset.mem_filter.1 (Finset.mem_inter.1 he).2).1
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨e₀, -⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty (Fin n) := ⟨e₀.1⟩
  -- the graph formed by the edges of `T`: distinct elements are distinct undirected edges
  let f : Fin n × Fin n → Sym2 (Fin n) := fun e => s(e.1, e.2)
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (f '' (T : Set (Fin n × Fin n)))
  have hinj : Set.InjOn f (T : Set (Fin n × Fin n)) := by
    intro e he e' he' hee'
    have h1 := hlt e (hTlive he)
    have h2 := hlt e' (hTlive he')
    rcases Sym2.eq_iff.1 hee' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · rw [h3, h4] at h1
      exact absurd h1 (lt_asymm h2)
  have hedge : G.edgeSet = f '' (T : Set (Fin n × Fin n)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext z
    constructor
    · exact fun h => h.1
    · intro hz
      refine ⟨hz, ?_⟩
      obtain ⟨e, he, rfl⟩ := hz
      rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
      exact (hlt e (hTlive he)).ne
  have hcard : G.edgeSet.ncard = T.card := by
    rw [hedge, hinj.ncard_image, Set.ncard_coe_finset]
  -- it has at least `n` edges, so it contains a cycle
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le (G := G) (by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega)
  -- the edges of `T` whose cyclic orientation is true
  let t : Finset (Fin n × Fin n) := T.filter fun e =>
    ∃ d ∈ c.darts, s(d.fst, d.snd) = s(e.1, e.2) ∧ π d.fst < π d.snd
  obtain ⟨u, hu, hTu⟩ := hT (Finset.filter_subset _ T : t ⊆ T)
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hu
  have hmem : ∀ e ∈ T, (ord σ e.1 e.2 = ord π e.1 e.2 ↔ e ∈ t) := by
    intro e he
    have h1 : e ∈ T ∩ rightSet live π σ ↔ e ∈ t := by rw [hTu]
    rw [← h1, Finset.mem_inter, rightSet, Finset.mem_filter]
    simp [he, hTlive he]
  -- `σ` orients the cycle cyclically
  have hup : ∀ d ∈ c.darts, σ d.fst < σ d.snd := by
    intro d hd
    have hne : d.fst ≠ d.snd := d.adj.ne
    have hdE : s(d.fst, d.snd) ∈ f '' (T : Set (Fin n × Fin n)) := by
      rw [← hedge]
      exact c.edges_subset_edgeSet (SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd)
    obtain ⟨e, he, hed⟩ := hdE
    have het : e ∈ t ↔ π d.fst < π d.snd := by
      constructor
      · intro h
        obtain ⟨d', hd', hd'e, hπ⟩ := (Finset.mem_filter.1 h).2
        -- a cycle uses every edge once, so `d'` is `d`
        have hdd : d' = d :=
          List.inj_on_of_nodup_map hc.edges_nodup hd' hd
            (show d'.edge = d.edge from hd'e.trans hed)
        rwa [hdd] at hπ
      · intro h
        exact Finset.mem_filter.2 ⟨he, d, hd, hed.symm, h⟩
    have hr := hmem e he
    rw [het] at hr
    rcases Sym2.eq_iff.1 hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hr
      exact lt_of_right_iff_lt hr
    · rw [h1, h2] at hr
      exact lt_of_right_swap_iff_lt hne hr
  have hlen : 0 < c.length := by
    have := hc.three_le_length
    omega
  exact lt_irrefl _ ((walk_le_of_darts_lt σ c hup).2 hlen)

/-- Fact 2.2 for `{C_σ}`: at most `(e M / (n - 1))^(n - 1)` traces on at most `M` edges. -/
theorem rightFamily_traces_le (live : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hlt : ∀ e ∈ live, e.1 < e.2) (hn : 2 ≤ n) (M : ℕ) (hM : n - 1 ≤ M)
    (S : Finset (Fin n × Fin n)) (hS : S.card ≤ M) :
    ((((rightFamily live π).image fun C => C ∩ S).card : ℕ) : ℝ)
      ≤ (Real.exp 1 * (M : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
  have h1 := card_traces_le (rightFamily live π) (n - 1)
    (rightFamily_shatters_card_le live π hlt) S
  have h2 : ∑ j ∈ range (n - 1 + 1), S.card.choose j ≤ ∑ j ∈ range (n - 1 + 1), M.choose j :=
    Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hS
  have h3 := sum_choose_le M (n - 1) (by omega) hM
  calc ((((rightFamily live π).image fun C => C ∩ S).card : ℕ) : ℝ)
      ≤ ((∑ j ∈ range (n - 1 + 1), M.choose j : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    _ = ∑ j ∈ range (n - 1 + 1), (M.choose j : ℝ) := by push_cast; rfl
    _ ≤ _ := h3

/-! ### The inequality between the constants -/

theorem Cfit_cast : (Cfit : ℝ) = 2 ^ 104 := by norm_num [Cfit]

theorem epsFitInv_cast : (epsFitInv : ℝ) = 62185757737120 := by
  norm_num [epsFitInv, h0, C0, tauInv, b0]

/-- `C_fit ε_fit² / 8 ≥ 200` (it is about `655.6`). -/
theorem fit_exponent_ge : (200 : ℝ) ≤ (Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 / 8 := by
  rw [Cfit_cast, epsFitInv_cast]
  norm_num

/-- `C_fit ε_fit² ≥ 2`, the side condition of Lemma 2.4. -/
theorem fit_two_le : (2 : ℝ) ≤ (Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 := by
  have := fit_exponent_ge
  linarith

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]

/-- `ρ = 12 C_fit e^{-C_fit ε_fit² / 8} ≤ ε_fit / 2`. -/
theorem fit_rho_le :
    12 * (Cfit : ℝ) * Real.exp (-((Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 / 8))
      ≤ 1 / (2 * (epsFitInv : ℝ)) := by
  have h1 : Real.exp (-((Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 / 8)) ≤ 1 / 2 ^ 200 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc (2 : ℝ) ^ 200 ≤ Real.exp ((200 : ℕ) : ℝ) := two_pow_le_exp 200
      _ ≤ Real.exp ((Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 / 8) :=
          Real.exp_le_exp.2 (by exact_mod_cast fit_exponent_ge)
  calc 12 * (Cfit : ℝ) * Real.exp (-((Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 / 8))
      ≤ 12 * (Cfit : ℝ) * (1 / 2 ^ 200) := by gcongr
    _ ≤ 1 / (2 * (epsFitInv : ℝ)) := by
        rw [Cfit_cast, epsFitInv_cast]
        norm_num

/-- The inequality of Appendix A for Lemma 4.1:
`2 (2 e N / (n - 1))^(n - 1) e^{-N ε_fit² / 8} ≤ ε_fit` for `N = C_fit n` and all `n ≥ 2`. -/
theorem fit_numeric (n : ℕ) (hn : 2 ≤ n) :
    2 * (Real.exp 1 * ((2 * (Cfit * n) : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
        * Real.exp (-(((Cfit * n : ℕ) : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2) / 8)
      ≤ 1 / (epsFitInv : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  simp only [Nat.add_sub_cancel]
  set x : ℝ := (Cfit : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2 / 8 with hx
  set ρ : ℝ := 12 * (Cfit : ℝ) * Real.exp (-x) with hρ
  have hC : (1 : ℝ) ≤ Cfit := by rw [Cfit_cast]; norm_num
  have hE : (0 : ℝ) < epsFitInv := by rw [epsFitInv_cast]; norm_num
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / (2 * (epsFitInv : ℝ)) := fit_rho_le
  have hρ2 : ρ ≤ 1 := hρ1.trans (by rw [epsFitInv_cast]; norm_num)
  have hbase : Real.exp 1 * ((2 * (Cfit * (m + 1)) : ℕ) : ℝ) / (m : ℝ) ≤ 12 * (Cfit : ℝ) := by
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    calc Real.exp 1 * (2 * ((Cfit : ℝ) * ((m : ℝ) + 1)))
        ≤ 3 * (2 * ((Cfit : ℝ) * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ 12 * (Cfit : ℝ) * m := by nlinarith
  have hexp : Real.exp (-(((Cfit * (m + 1) : ℕ) : ℝ) * (1 / (epsFitInv : ℝ)) ^ 2) / 8)
      = Real.exp (-x) ^ (m + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hx]
    push_cast
    ring
  rw [hexp]
  calc 2 * (Real.exp 1 * ((2 * (Cfit * (m + 1)) : ℕ) : ℝ) / (m : ℝ)) ^ m * Real.exp (-x) ^ (m + 1)
      ≤ 2 * (12 * (Cfit : ℝ)) ^ m * Real.exp (-x) ^ (m + 1) := by gcongr
    _ ≤ 2 * (12 * (Cfit : ℝ)) ^ (m + 1) * Real.exp (-x) ^ (m + 1) := by
        gcongr
        · linarith
        · omega
    _ = 2 * ρ ^ (m + 1) := by rw [hρ, mul_pow]; ring
    _ ≤ 2 * ρ := by
        have := pow_le_of_le_one hρ0 hρ2 (by omega : m + 1 ≠ 0)
        linarith
    _ ≤ 2 * (1 / (2 * (epsFitInv : ℝ))) := by linarith
    _ = 1 / (epsFitInv : ℝ) := by field_simp

/-! ### Lemma 4.1 -/

/-- The probability that a random edge is one on which `σ` is wrong is `D_σ / A`. -/
theorem fitWeights_P_notMem (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (h : 0 < ∑ e ∈ live, w e) (π σ : Equiv.Perm (Fin n)) :
    (fitWeights live w h).toDist.P (fun x => x ∉ rightSet live π σ)
      = (∑ e ∈ live.filter (fun e => ord σ e.1 e.2 ≠ ord π e.1 e.2), (w e : ℝ))
          / ∑ e ∈ live, (w e : ℝ) := by
  have htot : ((fitWeights live w h).total : ℝ) = ∑ e ∈ live, (w e : ℝ) := by
    rw [fitWeights_total]
    push_cast
    rfl
  rw [Dist.P_def, Finset.sum_div, Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ live)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hwx : (fitWeights live w h).toDist.w x = (w x : ℝ) / ∑ e ∈ live, (w e : ℝ) := by
      rw [NDist.toDist_w, htot]
      simp [fitWeights, hx]
    by_cases hq : ord σ x.1 x.2 = ord π x.1 x.2
    · simp [rightSet, hx, hq]
    · simp [rightSet, hx, hq, hwx]
  · intro x _ hx
    simp [rightSet, hx, NDist.toDist_w, fitWeights]

/-- **Lemma 4.1.**  `E D_P ≤ 2 ε_fit A`. -/
theorem fit_err (live : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (hlt : ∀ e ∈ live, e.1 < e.2) :
    (fit live w).E (ord π) (fun P =>
        ∑ e ∈ live.filter (fun e => ord P e.1 e.2 ≠ ord π e.1 e.2), (w e : ℝ))
      ≤ 2 / epsFitInv * ∑ e ∈ live, (w e : ℝ) := by
  classical
  set A : ℝ := ∑ e ∈ live, (w e : ℝ) with hA
  have hE0 : (0 : ℝ) < epsFitInv := by rw [epsFitInv_cast]; norm_num
  -- always `D_P ≤ A`
  have hgA : ∀ P : Equiv.Perm (Fin n),
      ∑ e ∈ live.filter (fun e => ord P e.1 e.2 ≠ ord π e.1 e.2), (w e : ℝ) ≤ A := fun P =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
      Nat.cast_nonneg _
  unfold fit
  split_ifs with hpos
  · have hApos : 0 < A := by
      rw [hA]
      exact_mod_cast hpos
    -- there is an edge, so `n ≥ 2`
    have hn : 2 ≤ n := by
      obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have h1 : (e.1 : ℕ) < (e.2 : ℕ) := hlt e he
      have h2 := e.2.isLt
      omega
    have hC1 : 1 ≤ Cfit := Nat.one_le_two_pow
    have hnN : n - 1 ≤ 2 * (Cfit * n) := by nlinarith [Nat.sub_le n 1]
    set d : Dist (Fin n × Fin n) := (fitWeights live w hpos).toDist with hd
    set ξ : ℝ := 1 / (epsFitInv : ℝ) with hξ
    have hξ0 : 0 < ξ := by positivity
    have hξ1 : ξ ≤ 1 := by
      rw [hξ, epsFitInv_cast]
      norm_num
    have hNξ : 2 ≤ ((Cfit * n : ℕ) : ℝ) * ξ ^ 2 := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h2 := fit_two_le
      have h3 : (0 : ℝ) ≤ (Cfit : ℝ) * ξ ^ 2 := by positivity
      push_cast
      nlinarith
    rw [Alg.E_sample_bind, NDist.iid_toDist]
    simp only [Alg.E_askSet_bind, Alg.E_pure]
    -- the bad event of Lemma 2.4
    let bad : (Fin (Cfit * n) → Fin n × Fin n) → Prop := fun es =>
      ∃ C ∈ rightFamily live π,
        d.P (fun x => x ∉ C) > ({k | es k ∉ C}.ncard : ℝ) / ((Cfit * n : ℕ) : ℝ) + ξ
    have hbad : (d.iid (Cfit * n)).P bad ≤ ξ :=
      (uniform_deviation d (rightFamily live π) (Cfit * n) ξ hξ0 hξ1 hNξ _
        fun S hS => rightFamily_traces_le live π hlt hn (2 * (Cfit * n)) hnN S hS).trans
        (fit_numeric n hn)
    -- outside the bad event `D_P ≤ ε A`, since `P` is right on every sampled edge
    have hpt : ∀ es : Fin (Cfit * n) → Fin n × Fin n, 0 < (d.iid (Cfit * n)).w es →
        ∑ e ∈ live.filter (fun e =>
            ord (fitChoose (univ.image es) (Alg.knowS (univ.image es) (ord π))) e.1 e.2
              ≠ ord π e.1 e.2), (w e : ℝ)
          ≤ ξ * A + A * (if bad es then 1 else 0) := by
      intro es hes
      set P := fitChoose (univ.image es) (Alg.knowS (univ.image es) (ord π)) with hP
      by_cases hb : bad es
      · rw [ite_eq_left hb]
        have h1 := hgA P
        have h2 : 0 ≤ ξ * A := by positivity
        linarith
      · rw [ite_eq_right hb]
        have hW : ∑ e ∈ live.filter (fun e => ord P e.1 e.2 ≠ ord π e.1 e.2), (w e : ℝ)
            = A * d.P (fun x => x ∉ rightSet live π P) := by
          rw [hd, fitWeights_P_notMem, ← hA]
          field_simp
        have hmem : rightSet live π P ∈ rightFamily live π :=
          Finset.mem_image_of_mem _ (Finset.mem_univ P)
        have hempty : {k | es k ∉ rightSet live π P} = (∅ : Set (Fin (Cfit * n))) := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact Finset.mem_filter.2
            ⟨mem_live_of_iid_toDist_w_pos live w hpos es hes k,
              fitChoose_spec π _ _ (Finset.mem_image_of_mem es (Finset.mem_univ k))⟩
        have hnb : ¬ (d.P (fun x => x ∉ rightSet live π P)
            > ({k | es k ∉ rightSet live π P}.ncard : ℝ) / ((Cfit * n : ℕ) : ℝ) + ξ) :=
          fun h => hb ⟨_, hmem, h⟩
        rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div, zero_add, not_lt] at hnb
        rw [hW]
        nlinarith
    calc (d.iid (Cfit * n)).E (fun es =>
          ∑ e ∈ live.filter (fun e =>
            ord (fitChoose (univ.image es) (Alg.knowS (univ.image es) (ord π))) e.1 e.2
              ≠ ord π e.1 e.2), (w e : ℝ))
        ≤ (d.iid (Cfit * n)).E (fun es => ξ * A + A * (if bad es then 1 else 0)) :=
          Dist.E_mono _ hpt
      _ = ξ * A + A * (d.iid (Cfit * n)).P bad := by
          rw [Dist.E_add, Dist.E_const, Dist.E_const_mul, Dist.E_indicator]
      _ ≤ ξ * A + A * ξ := by gcongr
      _ = 2 / (epsFitInv : ℝ) * A := by rw [hξ]; ring
  · have hA0 : A = 0 := by
      rw [hA]
      exact_mod_cast Nat.eq_zero_of_not_pos hpos
    simp only [Alg.E_pure]
    calc ∑ e ∈ live.filter (fun e => ord (1 : Equiv.Perm (Fin n)) e.1 e.2 ≠ ord π e.1 e.2),
          (w e : ℝ) ≤ A := hgA 1
      _ = 2 / (epsFitInv : ℝ) * A := by rw [hA0, mul_zero]

/-- The fit satisfies its specification. -/
theorem fit_spec : FitSpec (fit (n := n)) where
  legal := fit_legal
  cost := fit_cost
  err := fun live w π hlt _ => fit_err live w π hlt

end GenSort
