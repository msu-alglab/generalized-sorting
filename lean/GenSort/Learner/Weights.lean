import GenSort.Learner.Round
import GenSort.Predict.ScoreWindow
import GenSort.Predict.Rounds

/-!
# Weights and votes of a round (Section 4.1): the deterministic bookkeeping

For a round `c : Round n` whose state satisfies the invariant: the two weights of a class, the
bound `∑ √t_i ≤ Γ` (equation (1) of the paper), and the decomposition of the wrong weight of the
votes into the error of the fitted order, the missed targets and the flipped negative cells.
-/

namespace GenSort

variable {n : ℕ}

namespace Round

variable (c : Round n)

/-- The common factor between the light weights and their natural-number versions:
`a_i = aN i · kap`. -/
noncomputable def kap : ℝ := cc ^ (-((c.J : ℤ) - c.j)) / 33 ^ (8 * c.I)

/-- `Γ = 1/(1 - e^{-η/2}) = 1/(1 - c^{-4}) = 33⁴/(33⁴ - 32⁴) < 8.64`. -/
noncomputable def Gam : ℝ := 1 / (1 - cc ^ (-4 : ℤ))

/-- The total light weight `A = ∑_{e live} a_{i(e)}`. -/
noncomputable def Atot : ℝ := ∑ e ∈ c.st.live, c.aR (c.cls e)

/-- `D_P`: the light weight of the live edges on which the order `P` is wrong. -/
noncomputable def DP (π P : Equiv.Perm (Fin n)) : ℝ :=
  ∑ e ∈ c.st.live.filter (fun e => plab P e ≠ truth π e), c.aR (c.cls e)

/-- `B_i`: the positive cells of the residual table of class `i`. -/
def Bc (π P : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Cell n) :=
  (c.Fc P i).filter fun cell => cellPos (ord π) cell = true

theorem Gam_le : Gam ≤ 9 := by
  norm_num [Gam, cc]

theorem aR_pos (i : ℕ) : 0 < c.aR i := by
  exact zpow_pos cc_pos _

theorem tR_pos (i : ℕ) : 0 < c.tR i := by
  exact zpow_pos cc_pos _

theorem kap_pos : 0 < c.kap := by
  exact div_pos (zpow_pos cc_pos _) (by positivity)

theorem aR_le_tR (i : ℕ) : c.aR i ≤ c.tR i := by
  unfold aR tR
  apply zpow_le_zpow_right₀ one_lt_cc.le
  omega

/-- `8 I ≤ J - j`, in the integers. -/
theorem eight_mul_I_le (hj : c.j ≤ c.J) : 8 * (c.I : ℤ) ≤ (c.J : ℤ) - c.j := by
  have h : 8 * c.I ≤ c.J - c.j := by
    unfold I
    omega
  omega

theorem le_I_of_lt_K {i : ℕ} (hi : i < c.K) : i ≤ c.I := by
  unfold K at hi
  omega

/-- `t_i ≤ 1` for the classes of the round. -/
theorem tR_le_one (hj : c.j ≤ c.J) {i : ℕ} (hi : i < c.K) : c.tR i ≤ 1 := by
  unfold tR
  apply zpow_le_one_of_nonpos₀ one_lt_cc.le
  have h1 := c.eight_mul_I_le hj
  have h2 := c.le_I_of_lt_K hi
  omega

/-- `a_i = aN i · kap` for the classes of the round. -/
theorem aR_eq_aN_mul_kap (hj : c.j ≤ c.J) {i : ℕ} (hi : i < c.K) : c.aR i = c.aN i * c.kap := by
  have hiI : i ≤ c.I := c.le_I_of_lt_K hi
  have h1 : c.aR i = cc ^ (-((c.J : ℤ) - c.j)) * (32 ^ (8 * i) / 33 ^ (8 * i)) := by
    unfold aR
    rw [sub_eq_add_neg, zpow_add₀ cc_ne_zero]
    congr 1
    rw [zpow_neg, show (8 * (i : ℤ)) = ((8 * i : ℕ) : ℤ) by push_cast; ring, zpow_natCast, cc,
      div_pow, inv_div]
  have h2 : (33 : ℝ) ^ (8 * c.I) = 33 ^ (8 * i) * 33 ^ (8 * (c.I - i)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, kap, aN, h2]
  push_cast
  field_simp

/-- `√t_i ≤ (c^{-4})^{I - i}` for the classes of the round. -/
theorem sqrt_tR_le (hj : c.j ≤ c.J) {i : ℕ} (hi : i ≤ c.I) :
    Real.sqrt (c.tR i) ≤ (cc ^ (-4 : ℤ)) ^ (c.I - i) := by
  have hq : (0 : ℝ) ≤ (cc ^ (-4 : ℤ)) ^ (c.I - i) := pow_nonneg (zpow_pos cc_pos _).le _
  rw [Real.sqrt_le_left hq, ← pow_mul, ← zpow_natCast, ← zpow_mul]
  unfold tR
  apply zpow_le_zpow_right₀ one_lt_cc.le
  have h1 := c.eight_mul_I_le hj
  omega

/-- Equation (1): `∑_i √t_i ≤ Γ`. -/
theorem sum_sqrt_tR_le (hj : c.j ≤ c.J) : ∑ i : Fin c.K, Real.sqrt (c.tR i) ≤ Gam := by
  have hq0 : (0 : ℝ) < cc ^ (-4 : ℤ) := zpow_pos cc_pos _
  have hq1 : cc ^ (-4 : ℤ) < 1 := by norm_num [cc]
  have hK : c.K - 1 = c.I := rfl
  calc ∑ i : Fin c.K, Real.sqrt (c.tR i)
      ≤ ∑ i : Fin c.K, (cc ^ (-4 : ℤ)) ^ (c.I - i) :=
        Finset.sum_le_sum fun i _ => c.sqrt_tR_le hj (c.le_I_of_lt_K i.2)
    _ = ∑ i ∈ Finset.range c.K, (cc ^ (-4 : ℤ)) ^ (c.K - 1 - i) := by
        rw [hK]
        exact Fin.sum_univ_eq_sum_range (fun i => (cc ^ (-4 : ℤ)) ^ (c.I - i)) c.K
    _ = ∑ r ∈ Finset.range c.K, (cc ^ (-4 : ℤ)) ^ r :=
        Finset.sum_range_reflect (fun r => (cc ^ (-4 : ℤ)) ^ r) c.K
    _ ≤ Gam := by
        have h := geom_sum_mul_neg (cc ^ (-4 : ℤ)) c.K
        have h3 : (0 : ℝ) ≤ (cc ^ (-4 : ℤ)) ^ c.K := pow_nonneg hq0.le _
        unfold Gam
        rw [le_div_iff₀ (by linarith), h]
        linarith

variable {c} {G : SimpleGraph (Fin n)}

/-- Under the invariant every live edge has a class of the round. -/
theorem cls_lt_K (hInv : c.st.Inv G c.J c.j) {e : Edge n} (he : e ∈ c.st.live) :
    c.cls e < c.K := by
  have h := hInv.2 e he
  rw [Int.abs_eq_natAbs] at h
  unfold cls K I
  omega

/-- The weight of a live edge is `t` if its true label is the heavy label and `a` otherwise. -/
theorem wt_eq (hInv : c.st.Inv G c.J c.j) (π : Equiv.Perm (Fin n)) {e : Edge n}
    (he : e ∈ c.st.live) :
    wt π c.J c.j c.st e = if truth π e = c.zlab e then c.tR (c.cls e) else c.aR (c.cls e) := by
  have habs : ((c.cls e : ℕ) : ℤ) = |c.st.score e| := by
    rw [Int.abs_eq_natAbs]
    rfl
  unfold wt signedScore tR aR
  rw [habs]
  by_cases hs : c.st.score e ≤ 0
  · have hz : c.zlab e = true := by simp [zlab, hs]
    rw [hz, abs_of_nonpos hs]
    cases truth π e
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      congr 1
      ring
  · have hz : c.zlab e = false := by simp [zlab, hs]
    rw [hz, abs_of_pos (not_le.1 hs)]
    cases truth π e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte]

/-- `A ≤ W_j`. -/
theorem Atot_le_pot (hInv : c.st.Inv G c.J c.j) (π : Equiv.Perm (Fin n)) :
    c.Atot ≤ pot π c.J c.j c.st := by
  unfold Atot pot
  refine Finset.sum_le_sum fun e he => ?_
  rw [wt_eq hInv π he]
  split_ifs
  · exact c.aR_le_tR _
  · exact le_rfl

theorem Atot_eq (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J) :
    c.Atot = c.kap * ∑ e ∈ c.st.live, (c.aN (c.cls e) : ℝ) := by
  unfold Atot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [c.aR_eq_aN_mul_kap hj (cls_lt_K hInv he), mul_comm]

theorem DP_eq (hInv : c.st.Inv G c.J c.j) (hj : c.j ≤ c.J) (π P : Equiv.Perm (Fin n)) :
    c.DP π P = c.kap *
      ∑ e ∈ c.st.live.filter (fun e => ord P e.1 e.2 ≠ ord π e.1 e.2), (c.aN (c.cls e) : ℝ) := by
  unfold DP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [c.aR_eq_aN_mul_kap hj (cls_lt_K hInv (Finset.mem_filter.1 he).1), mul_comm]

/-- The cells of a residual table are edges of `G`, in both orientations. -/
theorem Fc_spec (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n)) (i : ℕ) :
    ∀ cell ∈ c.Fc P i, cell.1 ≠ cell.2 ∧ G.Adj cell.2 cell.1 ∧ G.Adj cell.1 cell.2 := by
  intro cell hcell
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hcell
  have hl : e ∈ c.st.live := (Finset.mem_filter.1 he).1
  obtain ⟨hlt, hadj⟩ := mem_edgesOf.1 (hInv.1 hl)
  unfold orient
  split_ifs
  · exact ⟨hlt.ne, hadj.symm, hadj⟩
  · exact ⟨hlt.ne', hadj, hadj.symm⟩

theorem card_Fc_le (c : Round n) (P : Equiv.Perm (Fin n)) (i : ℕ) : (c.Fc P i).card ≤ n * n := by
  have h := Finset.card_le_univ (c.Fc P i)
  rwa [Fintype.card_prod, Fintype.card_fin] at h

/-! ### Edges and cells -/

/-- `orient P` is injective on the edges in reference orientation. -/
theorem _root_.GenSort.orient_inj (P : Equiv.Perm (Fin n)) {e e' : Edge n} (he : e.1 < e.2)
    (he' : e'.1 < e'.2) (h : orient P e = orient P e') : e = e' := by
  unfold orient at h
  split_ifs at h
  · exact h
  · exfalso
    rw [h] at he
    exact lt_asymm he he'
  · exfalso
    rw [← h] at he'
    exact lt_asymm he he'
  · exact Prod.swap_injective h

/-- The cell of an edge is positive iff the order `P` is wrong on the edge. -/
theorem _root_.GenSort.cellPos_orient (π P : Equiv.Perm (Fin n)) {e : Edge n} (hne : e.1 ≠ e.2) :
    cellPos (ord π) (orient P e) = true ↔ plab P e ≠ truth π e := by
  unfold orient cellPos truth
  cases plab P e
  · simp
  · have h1 : (true ≠ ord π e.1 e.2) ↔ ¬ π e.1 < π e.2 := by
      rw [ne_comm, ne_eq, ord_eq_true]
    simp only [↓reduceIte]
    rw [h1, ord_eq_true]
    constructor
    · intro h
      exact not_lt.2 h.le
    · intro h
      exact lt_of_le_of_ne (not_lt.1 h) fun h' => hne (π.injective h').symm

theorem resid_subset_live (c : Round n) (P : Equiv.Perm (Fin n)) (i : ℕ) :
    c.resid P i ⊆ c.st.live :=
  Finset.filter_subset _ _

theorem cls_of_mem_resid {P : Equiv.Perm (Fin n)} {i : ℕ} {e : Edge n} (he : e ∈ c.resid P i) :
    c.cls e = i :=
  (Finset.mem_filter.1 he).2.1

theorem lt_of_mem_live (hInv : c.st.Inv G c.J c.j) {e : Edge n} (he : e ∈ c.st.live) :
    e.1 < e.2 :=
  (mem_edgesOf.1 (hInv.1 he)).1

/-- `orient P` is injective on the live edges. -/
theorem orient_injOn_live (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n))
    {s : Finset (Edge n)} (hs : s ⊆ c.st.live) : Set.InjOn (orient P) (s : Set (Edge n)) :=
  fun _ he _ he' h => orient_inj P (lt_of_mem_live hInv (hs he)) (lt_of_mem_live hInv (hs he')) h

/-- For an edge of the residual table of class `i`: its cell is in `B_i` iff `P` is wrong on
it. -/
theorem orient_mem_Bc (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n)) {i : ℕ}
    {e : Edge n} (he : e ∈ c.resid P i) :
    orient P e ∈ c.Bc π P i ↔ plab P e ≠ truth π e := by
  have hne : e.1 ≠ e.2 := (lt_of_mem_live hInv (resid_subset_live c P i he)).ne
  unfold Bc
  rw [Finset.mem_filter, cellPos_orient π P hne]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_image_of_mem _ he, h⟩⟩

/-- `B_i` consists of the cells of the edges of the residual table on which `P` is wrong. -/
theorem Bc_subset (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n)) (i : ℕ) :
    c.Bc π P i ⊆ ((c.resid P i).filter fun e => plab P e ≠ truth π e).image (orient P) := by
  intro cell hcell
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hcell).1
  exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, (orient_mem_Bc hInv π P he).1 hcell⟩, rfl⟩

/-! ### Sums over the classes as sums over the live edges -/

/-- A sum over the classes of a class weight times the number of edges of the residual table
with a property, as a sum over the live edges. -/
theorem sum_resid_filter (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n)) (g : ℕ → ℝ)
    (p : Edge n → Prop) [DecidablePred p] :
    ∑ i : Fin c.K, g i * (((c.resid P i).filter p).card : ℝ)
      = ∑ e ∈ c.st.live, if plab P e ≠ c.zlab e ∧ p e then g (c.cls e) else 0 := by
  have h1 : ∀ i : ℕ, g i * (((c.resid P i).filter p).card : ℝ)
      = ∑ e ∈ (c.st.live.filter fun e => plab P e ≠ c.zlab e ∧ p e).filter
          (fun e => c.cls e = i), g (c.cls e) := by
    intro i
    have hset : (c.resid P i).filter p
        = (c.st.live.filter fun e => plab P e ≠ c.zlab e ∧ p e).filter
          (fun e => c.cls e = i) := by
      ext e
      simp only [resid, Finset.mem_filter]
      tauto
    rw [hset, Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Fin.sum_univ_eq_sum_range (fun i => g i * (((c.resid P i).filter p).card : ℝ)) c.K,
    Finset.sum_congr rfl (fun i _ => h1 i),
    Finset.sum_fiberwise_of_maps_to
      (fun e he => Finset.mem_range.2 (cls_lt_K hInv (Finset.mem_filter.1 he).1)),
    Finset.sum_filter]

/-- If every cell of `S i` is the cell of an edge of the residual table of class `i` with the
property `p`, then `∑_i g_i |S i|` is at most the sum of `g` over the live residual edges with
`p`. -/
theorem sum_card_le_of_subset_image (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n))
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (p : Edge n → Prop) [DecidablePred p]
    (S : Fin c.K → Finset (Cell n))
    (hS : ∀ i : Fin c.K, S i ⊆ ((c.resid P i).filter p).image (orient P)) :
    ∑ i : Fin c.K, g i * ((S i).card : ℝ)
      ≤ ∑ e ∈ c.st.live, if plab P e ≠ c.zlab e ∧ p e then g (c.cls e) else 0 := by
  rw [← sum_resid_filter hInv P g p]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hg i)
  exact_mod_cast (Finset.card_le_card (hS i)).trans Finset.card_image_le

/-- If the cell of every edge of the residual table of class `i` with the property `p` is in
`S i`, then the sum of `g` over the live residual edges with `p` is at most `∑_i g_i |S i|`. -/
theorem sum_le_card_of_maps_to (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n))
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (p : Edge n → Prop) [DecidablePred p]
    (S : Fin c.K → Finset (Cell n))
    (hS : ∀ i : Fin c.K, ∀ e ∈ c.resid P i, p e → orient P e ∈ S i) :
    ∑ e ∈ c.st.live, (if plab P e ≠ c.zlab e ∧ p e then g (c.cls e) else 0)
      ≤ ∑ i : Fin c.K, g i * ((S i).card : ℝ) := by
  rw [← sum_resid_filter hInv P g p]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hg i)
  have hinj : Set.InjOn (orient P) (((c.resid P i).filter p : Finset (Edge n)) : Set (Edge n)) :=
    orient_injOn_live hInv P ((Finset.filter_subset _ _).trans (resid_subset_live c P i))
  rw [← Finset.card_image_of_injOn hinj]
  refine Nat.cast_le.2 (Finset.card_le_card fun cell hcell => ?_)
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hcell
  exact hS i e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2

/-- `∑_i a_i f_i ≤ A`. -/
theorem sum_aR_Fc_le (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n)) :
    ∑ i : Fin c.K, c.aR i * (c.Fc P i).card ≤ c.Atot := by
  have h := sum_card_le_of_subset_image hInv P c.aR (fun i => (c.aR_pos i).le) (fun _ => True)
    (fun i : Fin c.K => c.Fc P i) (fun i => by
      rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
      exact Finset.Subset.refl _)
  refine h.trans ?_
  unfold Atot
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact (c.aR_pos _).le

/-- `Z = ∑_i t_i |B_i| ≤ W_j`. -/
theorem sum_tR_Bc_le (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n)) :
    ∑ i : Fin c.K, c.tR i * (c.Bc π P i).card ≤ pot π c.J c.j c.st := by
  have h := sum_card_le_of_subset_image hInv P c.tR (fun i => (c.tR_pos i).le)
    (fun e => plab P e ≠ truth π e) (fun i : Fin c.K => c.Bc π P i)
    (fun i => Bc_subset hInv π P i)
  refine h.trans ?_
  unfold pot
  refine Finset.sum_le_sum fun e he => ?_
  split_ifs with h1
  · rw [wt_eq hInv π he]
    have h2 : truth π e = c.zlab e := by
      revert h1
      cases plab P e <;> cases truth π e <;> cases c.zlab e <;> simp
    simp only [h2, ↓reduceIte, le_refl]
  · exact (wt_pos π c.J c.j c.st e).le

/-- Equation (2): `∑_i a_i |B_i| ≤ D_P`. -/
theorem sum_aR_Bc_le_DP (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n)) :
    ∑ i : Fin c.K, c.aR i * (c.Bc π P i).card ≤ c.DP π P := by
  have h := sum_card_le_of_subset_image hInv P c.aR (fun i => (c.aR_pos i).le)
    (fun e => plab P e ≠ truth π e) (fun i : Fin c.K => c.Bc π P i)
    (fun i => Bc_subset hInv π P i)
  refine h.trans ?_
  unfold DP
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ => ?_
  have ha := (c.aR_pos (c.cls e)).le
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · exact ha
  · exact le_rfl

open Classical in
/-- The vote on a live edge: the fitted label, flipped if the edge is in the residual table of
its class and its cell is in the flip set of the class. -/
theorem votes_of_live (hInv : c.st.Inv G c.J c.j) (P : Equiv.Perm (Fin n))
    (flips : Fin c.K → Finset (Cell n)) {e : Edge n} (he : e ∈ c.st.live) :
    c.votes P flips e
      = if plab P e ≠ c.zlab e ∧ (∃ h : c.cls e < c.K, orient P e ∈ flips ⟨c.cls e, h⟩)
        then !plab P e else plab P e := by
  have hK := cls_lt_K hInv he
  have hres : e ∈ c.resid P (c.cls e) ↔ plab P e ≠ c.zlab e := by
    simp [resid, he]
  have hex : (∃ h : c.cls e < c.K, orient P e ∈ flips ⟨c.cls e, h⟩)
      ↔ orient P e ∈ flips ⟨c.cls e, hK⟩ := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hK, h⟩⟩
  simp only [hex]
  simp only [votes, hK, ↓reduceDIte, hres]

/-- The wrong weight of the votes: a wrong vote is on an edge on which `P` is wrong and follows
the heavy label (light weight, part of `D_P`), or a positive cell left unflipped (a missed
target, weight `t_i`), or a negative cell flipped (weight `a_i`).  The positive cells are counted
in `D_P` with weight `a_i`, which is given back on the left. -/
theorem wrongWt_votes_le (hInv : c.st.Inv G c.J c.j) (π P : Equiv.Perm (Fin n))
    (flips : Fin c.K → Finset (Cell n)) :
    wrongWt π c.J c.j c.st (c.votes P flips) + ∑ i : Fin c.K, c.aR i * (c.Bc π P i).card
      ≤ c.DP π P + ∑ i : Fin c.K, c.tR i * (c.Bc π P i \ flips i).card
        + ∑ i : Fin c.K, c.aR i * (flips i \ c.Bc π P i).card := by
  classical
  -- `fl e`: the cell of `e` is in the flip set of its class
  let fl : Edge n → Prop := fun e => ∃ h : c.cls e < c.K, orient P e ∈ flips ⟨c.cls e, h⟩
  have hflip : ∀ (i : Fin c.K) (e : Edge n), e ∈ c.resid P i → (fl e ↔ orient P e ∈ flips i) := by
    intro i e he
    have hcl : c.cls e = i := cls_of_mem_resid he
    have hi : (⟨c.cls e, hcl ▸ i.2⟩ : Fin c.K) = i := Fin.ext hcl
    constructor
    · rintro ⟨h, hmem⟩
      rwa [hi] at hmem
    · intro hmem
      exact ⟨hcl ▸ i.2, by rwa [hi]⟩
  -- the positive cells, counted with the light weight, are errors of `P` in the residual tables
  have h1 := sum_card_le_of_subset_image hInv P c.aR (fun i => (c.aR_pos i).le)
    (fun e => plab P e ≠ truth π e) (fun i : Fin c.K => c.Bc π P i)
    (fun i => Bc_subset hInv π P i)
  -- the missed targets
  have h2 := sum_le_card_of_maps_to hInv P c.tR (fun i => (c.tR_pos i).le)
    (fun e => plab P e ≠ truth π e ∧ ¬ fl e) (fun i : Fin c.K => c.Bc π P i \ flips i)
    (fun i e he hp => Finset.mem_sdiff.2
      ⟨(orient_mem_Bc hInv π P he).2 hp.1, fun hmem => hp.2 ((hflip i e he).2 hmem)⟩)
  -- the flipped negative cells
  have h3 := sum_le_card_of_maps_to hInv P c.aR (fun i => (c.aR_pos i).le)
    (fun e => ¬ plab P e ≠ truth π e ∧ fl e) (fun i : Fin c.K => flips i \ c.Bc π P i)
    (fun i e he hp => Finset.mem_sdiff.2
      ⟨(hflip i e he).1 hp.2, fun hmem => hp.1 ((orient_mem_Bc hInv π P he).1 hmem)⟩)
  -- edge by edge
  have h4 : wrongWt π c.J c.j c.st (c.votes P flips)
      + ∑ e ∈ c.st.live,
          (if plab P e ≠ c.zlab e ∧ plab P e ≠ truth π e then c.aR (c.cls e) else 0)
      ≤ c.DP π P
        + ∑ e ∈ c.st.live,
          (if plab P e ≠ c.zlab e ∧ (plab P e ≠ truth π e ∧ ¬ fl e) then c.tR (c.cls e) else 0)
        + ∑ e ∈ c.st.live,
          (if plab P e ≠ c.zlab e ∧ (¬ plab P e ≠ truth π e ∧ fl e) then c.aR (c.cls e)
            else 0) := by
    unfold wrongWt DP
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hv : c.votes P flips e
        = if plab P e ≠ c.zlab e ∧ fl e then !plab P e else plab P e :=
      votes_of_live hInv P flips he
    rw [hv, wt_eq hInv π he]
    by_cases hf : fl e <;> cases plab P e <;> cases truth π e <;> cases c.zlab e <;>
      simp [hf, add_comm]
  linarith

end Round

end GenSort
