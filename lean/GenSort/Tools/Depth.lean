import GenSort.Core.Dist

/-!
# Depth orders and Lemma 2.5 (leave one out)

In a finite acyclic directed graph, the depth of a node is the number of arcs of a longest path
starting at it.  Graphs are finite sets of arcs `(tail, head)`.  Acyclicity is certified by a
rank function that increases along every arc (`RankInc`).
-/

namespace GenSort

open Finset

variable {ν : Type} [DecidableEq ν]

/-- Longest path starting at `x` with at most `k` arcs. -/
def depthAux (A : Finset (ν × ν)) : ℕ → ν → ℕ
  | 0, _ => 0
  | k + 1, x => (A.filter fun a => a.1 = x).sup fun a => depthAux A k a.2 + 1

/-- The depth of a node: the number of arcs of a longest path starting at it.  (Meaningful for
acyclic `A`, where no path has `card ν` arcs.) -/
def depth [Fintype ν] (A : Finset (ν × ν)) (x : ν) : ℕ := depthAux A (Fintype.card ν) x

/-- Every arc increases the rank: a certificate of acyclicity. -/
def RankInc (rk : ν → ℕ) (A : Finset (ν × ν)) : Prop := ∀ a ∈ A, rk a.1 < rk a.2

/-- In the depth order given by a depth function `dp`, `x` comes before `y`: decreasing depth,
ties broken by the identifier (the linear order of `ν`). -/
def depthBefore [LinearOrder ν] (dp : ν → ℕ) (x y : ν) : Prop :=
  dp y < dp x ∨ (dp x = dp y ∧ x < y)

/-! ### Basic facts about `depthAux` -/

theorem depthAux_succ (A : Finset (ν × ν)) (k : ℕ) (x : ν) :
    depthAux A (k + 1) x = (A.filter fun a => a.1 = x).sup fun a => depthAux A k a.2 + 1 := rfl

/-- `depthAux` is monotone in the arc set, for every fuel. -/
theorem depthAux_mono {A A' : Finset (ν × ν)} (hAA' : A ⊆ A') (k : ℕ) (x : ν) :
    depthAux A k x ≤ depthAux A' k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [depthAux_succ, depthAux_succ]
    refine Finset.sup_le fun a ha => ?_
    have ha' : a ∈ A'.filter fun a => a.1 = x := by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨hAA' ha.1, ha.2⟩
    exact le_trans (Nat.succ_le_succ (ih a.2))
      (Finset.le_sup (f := fun a => depthAux A' k a.2 + 1) ha')

omit [DecidableEq ν] in
theorem RankInc.mono {rk : ν → ℕ} {A A' : Finset (ν × ν)} (h : RankInc rk A') (hAA' : A ⊆ A') :
    RankInc rk A := fun a ha => h a (hAA' ha)

theorem RankInc.union {rk : ν → ℕ} {A B : Finset (ν × ν)} (hA : RankInc rk A)
    (hB : RankInc rk B) : RankInc rk (A ∪ B) := fun a ha => by
  rcases Finset.mem_union.mp ha with h | h
  · exact hA a h
  · exact hB a h

theorem RankInc.biUnion {ι : Type} {rk : ν → ℕ} {s : Finset ι} {B : ι → Finset (ν × ν)}
    (hB : ∀ k ∈ s, RankInc rk (B k)) : RankInc rk (s.biUnion B) := fun a ha => by
  obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.mp ha
  exact hB k hk a hak

variable [Fintype ν]

/-- With `k` at least the number of nodes of rank above that of `x`, one more unit of fuel does
not change `depthAux` at `x`: a path with `k + 1` arcs from `x` would visit `k + 1` nodes of
larger rank. -/
theorem depthAux_stable_succ {A : Finset (ν × ν)} {rk : ν → ℕ} (h : RankInc rk A) (k : ℕ) (x : ν)
    (hk : (univ.filter fun z => rk x < rk z).card ≤ k) :
    depthAux A (k + 1) x = depthAux A k x := by
  induction k generalizing x with
  | zero =>
    have hempty : (A.filter fun a => a.1 = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hax
      have hlt := h a ha
      have hmem : a.2 ∈ univ.filter fun z => rk x < rk z := by
        simp [← hax, hlt]
      have h0 : (univ.filter fun z => rk x < rk z) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      rw [h0] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    rw [depthAux_succ, hempty]
    rfl
  | succ k ih =>
    rw [depthAux_succ, depthAux_succ A k]
    refine Finset.sup_congr rfl fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have hlt := h a ha.1
    have hss : (univ.filter fun z => rk a.2 < rk z) ⊂ (univ.filter fun z => rk x < rk z) := by
      have hsub : (univ.filter fun z => rk a.2 < rk z) ⊆ (univ.filter fun z => rk x < rk z) := by
        intro z
        simp only [mem_filter, mem_univ, true_and]
        intro hz
        rw [← ha.2]
        exact lt_trans hlt hz
      rw [Finset.ssubset_iff_of_subset hsub]
      exact ⟨a.2, by simp [← ha.2, hlt], by simp⟩
    have hcard := Finset.card_lt_card hss
    rw [ih a.2 (by omega)]

omit [DecidableEq ν] in
theorem card_rank_above_lt (rk : ν → ℕ) (x : ν) :
    (univ.filter fun z => rk x < rk z).card < Fintype.card ν := by
  have hss : (univ.filter fun z => rk x < rk z) ⊂ univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨x, mem_univ x, by simp⟩
  simpa using Finset.card_lt_card hss

/-- The fixed-point equation of the depth in an acyclic graph. -/
theorem depth_eq_sup {A : Finset (ν × ν)} {rk : ν → ℕ} (h : RankInc rk A) (x : ν) :
    depth A x = (A.filter fun a => a.1 = x).sup fun a => depth A a.2 + 1 :=
  (depthAux_stable_succ h (Fintype.card ν) x (card_rank_above_lt rk x).le).symm

/-- A node of positive depth has an arc to a node of depth exactly one less. -/
theorem exists_arc_depth_succ {A : Finset (ν × ν)} {rk : ν → ℕ} (h : RankInc rk A) {x : ν}
    (hx : 0 < depth A x) : ∃ y, (x, y) ∈ A ∧ depth A y + 1 = depth A x := by
  have hne : (A.filter fun a => a.1 = x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [depth_eq_sup h x, hempty] at hx
    exact absurd hx (by simp)
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ hne fun a => depth A a.2 + 1
  rw [Finset.mem_filter] at ha
  refine ⟨a.2, ?_, ?_⟩
  · have : (x, a.2) = a := by rw [← ha.2]
    rw [this]
    exact ha.1
  · rw [depth_eq_sup h x, hsup]

/-- If an arc `x → y` is present, `x` is deeper than `y`. -/
theorem depth_lt_of_arc {A : Finset (ν × ν)} {rk : ν → ℕ} (h : RankInc rk A) {x y : ν}
    (hxy : (x, y) ∈ A) : depth A y < depth A x := by
  have hmem : (x, y) ∈ A.filter fun a => a.1 = x := by simp [hxy]
  calc depth A y < depth A y + 1 := Nat.lt_succ_self _
    _ ≤ (A.filter fun a => a.1 = x).sup fun a => depth A a.2 + 1 :=
        Finset.le_sup (f := fun a => depth A a.2 + 1) hmem
    _ = depth A x := (depth_eq_sup h x).symm

/-- Depths cannot grow when arcs are removed. -/
theorem depth_mono {A A' : Finset (ν × ν)} (hAA' : A ⊆ A') (x : ν) : depth A x ≤ depth A' x :=
  depthAux_mono hAA' _ x

/-! ### The deterministic core of Lemma 2.5 -/

/-- If a subgraph `A'` of an acyclic graph `A` keeps, for every node of positive depth, an arc to
a node of depth one less (a designated arc), then the depths in `A'` are those in `A`. -/
theorem depth_eq_of_designated {A A' : Finset (ν × ν)} {rk : ν → ℕ} (h : RankInc rk A)
    (hAA' : A' ⊆ A)
    (hdes : ∀ x, 0 < depth A x → ∃ y, (x, y) ∈ A' ∧ depth A y + 1 = depth A x) :
    depth A' = depth A := by
  have h' : RankInc rk A' := h.mono hAA'
  have hge : ∀ n x, depth A x ≤ n → depth A x ≤ depth A' x := by
    intro n
    induction n with
    | zero => intro x hx; omega
    | succ n ih =>
      intro x hx
      rcases Nat.eq_zero_or_pos (depth A x) with h0 | hpos
      · omega
      · obtain ⟨y, hy, hyx⟩ := hdes x hpos
        have h1 := ih y (by omega)
        have h2 := depth_lt_of_arc h' hy
        omega
  funext x
  exact le_antisymm (depth_mono hAA' x) (hge _ x le_rfl)

/-- The charging argument of Lemma 2.5 (Figure 5).  The graph is `H0` together with the arc sets
`B k`, whose arcs have tails in `U`.  Deleting the contribution of index `j` changes the depth
function for at most `|U|` indices `j`: such a `j` is the only contributor of a designated arc,
and it is charged to the tail of that arc. -/
theorem card_depth_change_le {ι : Type} [DecidableEq ι] [Fintype ι]
    (H0 : Finset (ν × ν)) (B : ι → Finset (ν × ν)) (U : Finset ν) (rk : ν → ℕ)
    (hH0 : RankInc rk H0) (hB : ∀ k, RankInc rk (B k)) (hU : ∀ k, ∀ a ∈ B k, a.1 ∈ U)
    (S : Finset ι)
    (hS : ∀ j ∈ S, depth (H0 ∪ (univ.erase j).biUnion B) ≠ depth (H0 ∪ univ.biUnion B)) :
    S.card ≤ U.card := by
  classical
  have hrk : RankInc rk (H0 ∪ univ.biUnion B) := hH0.union (RankInc.biUnion fun k _ => hB k)
  -- designate, for each node of positive depth, an arc to a node of depth one less
  have hdes : ∀ x, ∃ y, 0 < depth (H0 ∪ univ.biUnion B) x →
      (x, y) ∈ H0 ∪ univ.biUnion B ∧
        depth (H0 ∪ univ.biUnion B) y + 1 = depth (H0 ∪ univ.biUnion B) x := by
    intro x
    by_cases hx : 0 < depth (H0 ∪ univ.biUnion B) x
    · obtain ⟨y, hy⟩ := exists_arc_depth_succ hrk hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose des hdes using hdes
  have hsub : ∀ j, H0 ∪ (univ.erase j).biUnion B ⊆ H0 ∪ univ.biUnion B := fun j =>
    Finset.union_subset_union_right
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _))
  -- a designated arc missing without `j` is contributed by `j`
  have hin : ∀ j x, 0 < depth (H0 ∪ univ.biUnion B) x →
      (x, des x) ∉ H0 ∪ (univ.erase j).biUnion B → (x, des x) ∈ B j := by
    intro j x hx hnot
    have hmem := (hdes x hx).1
    rw [Finset.mem_union, Finset.mem_biUnion] at hmem
    rw [Finset.mem_union, Finset.mem_biUnion, not_or] at hnot
    rcases hmem with h0 | ⟨k, _, hk⟩
    · exact absurd h0 hnot.1
    · by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact absurd ⟨k, Finset.mem_erase.mpr ⟨hkj, mem_univ k⟩, hk⟩ hnot.2
  refine Finset.card_le_card_of_forall_subsingleton
    (fun j x => 0 < depth (H0 ∪ univ.biUnion B) x ∧ (x, des x) ∉ H0 ∪ (univ.erase j).biUnion B)
    ?_ ?_
  · -- every index in `S` loses a designated arc, whose tail is in `U`
    intro j hj
    by_contra hcon
    refine hS j hj (depth_eq_of_designated hrk (hsub j) fun x hx => ?_)
    refine ⟨des x, ?_, (hdes x hx).2⟩
    by_contra hnot
    exact hcon ⟨x, hU j _ (hin j x hx hnot), hx, hnot⟩
  · -- a designated arc has at most one only contributor
    intro x _ j hj j' hj'
    by_contra hne
    have hmem : (x, des x) ∈ B j := hin j x hj.2.1 hj.2.2
    refine hj'.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, ?_, hmem⟩))
    exact Finset.mem_erase.mpr ⟨hne, mem_univ j⟩

/-! ### Reindexing the union of the other variables -/

omit [Fintype ν] in
theorem biUnion_castSucc_eq {M : ℕ} (B : Fin (M + 1) → Finset (ν × ν)) :
    (univ.biUnion fun k : Fin M => B k.castSucc) = (univ.erase (Fin.last M)).biUnion B := by
  ext a
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, mem_univ _⟩, hk⟩
  · rintro ⟨k, hne, hk⟩
    obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hne).1
    exact ⟨k', mem_univ _, hk⟩

omit [Fintype ν] in
theorem biUnion_swap_eq {ι : Type} [DecidableEq ι] [Fintype ι] (B : ι → Finset (ν × ν))
    (j l : ι) :
    ((univ.erase l).biUnion fun k => B (Equiv.swap j l k)) = (univ.erase j).biUnion B := by
  ext a
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, ha⟩
    refine ⟨Equiv.swap j l k, Finset.mem_erase.mpr ⟨?_, mem_univ _⟩, ha⟩
    intro hkj
    have hkl : k = l := by
      have h := congrArg (Equiv.swap j l) hkj
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h
    exact (Finset.mem_erase.mp hk).1 hkl
  · rintro ⟨k, hk, ha⟩
    refine ⟨Equiv.swap j l k, Finset.mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
    · intro hkl
      have hkj : k = j := by
        have h := congrArg (Equiv.swap j l) hkl
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h
      exact (Finset.mem_erase.mp hk).1 hkj
    · rwa [Equiv.swap_apply_self]

/-- **Lemma 2.5** (leave one out), for independent identically distributed variables.
Let `X_1, …, X_{M+1}` be independent draws from `d`.  Fix a set `H0` of arcs, a set `U` of nodes
and a map `α` from values to sets of arcs with tails in `U`, all arcs increasing a common rank
`rk` (so every union is acyclic).  Let `E` be a set of pairs (value, depth function) such that
`(X_j, depth of the graph of all M+1 variables) ∉ E` for every `j`.  Then
`P((X_{M+1}, depth of the graph of X_1, …, X_M) ∈ E) ≤ |U| / (M + 1)`. -/
theorem leave_one_out {Ω : Type} [Fintype Ω] (d : Dist Ω) (M : ℕ)
    (H0 : Finset (ν × ν)) (α : Ω → Finset (ν × ν)) (U : Finset ν) (rk : ν → ℕ)
    (hH0 : RankInc rk H0) (hα : ∀ x, RankInc rk (α x) ∧ ∀ a ∈ α x, a.1 ∈ U)
    (E : Ω → (ν → ℕ) → Prop)
    (hE : ∀ (e : Fin (M + 1) → Ω) (j : Fin (M + 1)),
      ¬ E (e j) (depth (H0 ∪ Finset.univ.biUnion fun k => α (e k)))) :
    (d.iid (M + 1)).P (fun e =>
        E (e (Fin.last M)) (depth (H0 ∪ Finset.univ.biUnion fun k : Fin M => α (e k.castSucc))))
      ≤ (U.card : ℝ) / (M + 1) := by
  classical
  -- `g j e` indicates the event for variable `j` against the graph of the other variables
  let g : Fin (M + 1) → (Fin (M + 1) → Ω) → ℝ := fun j e =>
    if E (e j) (depth (H0 ∪ (univ.erase j).biUnion fun k => α (e k))) then 1 else 0
  have hlast : (d.iid (M + 1)).P (fun e =>
        E (e (Fin.last M)) (depth (H0 ∪ Finset.univ.biUnion fun k : Fin M => α (e k.castSucc))))
      = (d.iid (M + 1)).E (g (Fin.last M)) := by
    unfold Dist.P
    refine Dist.E_congr _ fun e _ => ?_
    beta_reduce
    rw [biUnion_castSucc_eq (fun k => α (e k))]
  -- exchangeability: every index is as good as the last one
  have hperm : ∀ j, (d.iid (M + 1)).E (g j) = (d.iid (M + 1)).E (g (Fin.last M)) := by
    intro j
    rw [← Dist.iid_E_perm d (M + 1) (Equiv.swap j (Fin.last M)) (g (Fin.last M))]
    refine Dist.E_congr _ fun e _ => ?_
    show g j e = (if E ((e ∘ Equiv.swap j (Fin.last M)) (Fin.last M))
      (depth (H0 ∪ (univ.erase (Fin.last M)).biUnion
        fun k => α ((e ∘ Equiv.swap j (Fin.last M)) k))) then 1 else 0)
    simp only [Function.comp_apply, Equiv.swap_apply_right]
    rw [biUnion_swap_eq (fun k => α (e k)) j (Fin.last M)]
  -- pointwise, at most `|U|` indices are in the event
  have hcount : ∀ e : Fin (M + 1) → Ω, ∑ j, g j e ≤ (U.card : ℝ) := by
    intro e
    show (∑ j, if E (e j) (depth (H0 ∪ (univ.erase j).biUnion fun k => α (e k))) then (1 : ℝ)
      else 0) ≤ (U.card : ℝ)
    rw [Finset.sum_boole]
    have hcard := card_depth_change_le H0 (fun k => α (e k)) U rk hH0 (fun k => (hα (e k)).1)
      (fun k => (hα (e k)).2)
      (univ.filter fun j => E (e j) (depth (H0 ∪ (univ.erase j).biUnion fun k => α (e k))))
      (fun j hj heq => by
        have hEj := (Finset.mem_filter.mp hj).2
        rw [heq] at hEj
        exact hE e j hEj)
    exact_mod_cast hcard
  have hsum : (M + 1 : ℝ) * (d.iid (M + 1)).E (g (Fin.last M)) ≤ U.card := by
    calc (M + 1 : ℝ) * (d.iid (M + 1)).E (g (Fin.last M))
        = ∑ j : Fin (M + 1), (d.iid (M + 1)).E (g j) := by
          rw [Finset.sum_congr rfl fun j _ => hperm j]
          simp
      _ = (d.iid (M + 1)).E (fun e => ∑ j, g j e) := (Dist.E_sum _ _ _).symm
      _ ≤ U.card := Dist.E_le_of_forall_le _ fun e _ => hcount e
  rw [hlast, le_div_iff₀ (by positivity)]
  linarith [hsum]

end GenSort
