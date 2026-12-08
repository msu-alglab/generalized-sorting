import GenSort.FairBits.Limit
import GenSort.Predict.Rounds
import GenSort.Repair.Count

/-!
# The fallback of Section 9: compare all edges

"If a draw exhausts them, abandon the run, compare all `m` edges, and output the topological
order of their true directions, which is `π`."  And, for the prediction stage alone, an
abandoned run "outputs the true directions, with no wrong prediction".

* `askEdges G f` — compare every edge of `G` once (in its reference orientation) and output `f`
  of the answers.  It has no random nodes (`askEdges_fairBits`), makes only legal comparisons
  (`askEdges_legal`) and makes at most `m` comparisons on every run (`askEdges_maxCost_le`).
* `compareAll G` — the fallback of the algorithm: output a position map that orders every edge
  as answered.  It outputs `π` whenever consecutive vertices of `π` are adjacent
  (`compareAll_outs`).
* `compareAllDirs G` — the fallback of the prediction stage: output the directions as answered.
  Its output is a prediction (`compareAllDirs_isPrediction`) with no wrong edge
  (`compareAllDirs_numWrong`), for every order `π`.
-/

namespace GenSort

namespace Alg

variable {V : Type} [DecidableEq V]

/-- `askList` has no random nodes. -/
theorem fairBits_askList (l : List (V × V)) : (askList l).FairBits := by
  induction l with
  | nil => trivial
  | cons p l ih => exact fun b => fairBits_bind ih fun _ => trivial

theorem fairBits_askSet (s : Finset (V × V)) : (askSet s).FairBits :=
  fairBits_askList _

/-- `askList l` makes at most `|l|` comparisons on every run. -/
theorem maxCost_askList_le (o : V → V → Bool) (l : List (V × V)) :
    (askList l).maxCost o ≤ l.length := by
  induction l with
  | nil => simp [askList, maxCost]
  | cons p l ih =>
    have h := maxCost_bind_le o (askList l)
      (fun f => ret fun x y => if (x, y) = p then o p.1 p.2 else f x y) 0
      (fun _ _ => by simp [maxCost])
    simp only [askList, maxCost, List.length_cons]
    omega

theorem maxCost_askSet_le (o : V → V → Bool) (s : Finset (V × V)) :
    (askSet s).maxCost o ≤ s.card := by
  have h := maxCost_askList_le o s.toList
  rwa [Finset.length_toList] at h

end Alg

variable {n : ℕ} {α : Type}

/-! ### Comparing all edges -/

/-- Compare every edge of `G` once, in its reference orientation, and output `f` of the
answers. -/
noncomputable def askEdges (G : SimpleGraph (Fin n)) (f : (Fin n → Fin n → Bool) → α) :
    Alg (Fin n) α :=
  Alg.askSet (edgesOf G) >>= fun a => Alg.ret (f a)

/-- Comparing all edges needs no random nodes. -/
theorem askEdges_fairBits (G : SimpleGraph (Fin n)) (f : (Fin n → Fin n → Bool) → α) :
    (askEdges G f).FairBits :=
  Alg.fairBits_bind (Alg.fairBits_askSet _) fun _ => trivial

/-- Comparing all edges compares adjacent vertices only. -/
theorem askEdges_legal (G : SimpleGraph (Fin n)) (f : (Fin n → Fin n → Bool) → α) :
    (askEdges G f).Legal G.Adj :=
  Alg.legal_bind ((Alg.legal_askSet _).2 fun _ hp => (mem_edgesOf.1 hp).2) fun _ => trivial

/-- Comparing all edges makes at most `m` comparisons on every run. -/
theorem askEdges_maxCost_le (G : SimpleGraph (Fin n)) (f : (Fin n → Fin n → Bool) → α)
    (o : Fin n → Fin n → Bool) : (askEdges G f).maxCost o ≤ G.edgeSet.ncard := by
  have h1 := Alg.maxCost_bind_le o (Alg.askSet (edgesOf G))
    (fun a => Alg.ret (f a)) 0 (fun _ _ => by simp [Alg.maxCost])
  have h2 := Alg.maxCost_askSet_le o (edgesOf G)
  rw [card_edgesOf] at h2
  exact h1.trans (by omega)

/-- The only output of `askEdges G f`: `f` of the answers on the edges. -/
theorem askEdges_outs (G : SimpleGraph (Fin n)) (f : (Fin n → Fin n → Bool) → α)
    (o : Fin n → Fin n → Bool) : (askEdges G f).outs o = {f (Alg.knowS (edgesOf G) o)} := by
  ext a
  rw [askEdges, Alg.mem_outs_bind, Alg.outs_askSet]
  simp

/-- On an edge in its reference orientation, the recorded answer is the answer. -/
theorem knowS_edgesOf {G : SimpleGraph (Fin n)} (o : Fin n → Fin n → Bool) {x y : Fin n}
    (hxy : x < y) (hadj : G.Adj x y) : Alg.knowS (edgesOf G) o x y = o x y := by
  have he : (x, y) ∈ edgesOf G := mem_edgesOf.2 ⟨hxy, hadj⟩
  simp [Alg.knowS, he]

/-! ### The fallback of the algorithm: the order of the true directions -/

open Classical in
/-- An order compatible with the answers `a` on the pairs of `s`: a position map `σ` with
`σ x < σ y` iff `a x y`, for all `(x, y) ∈ s` (the identity if there is none). -/
noncomputable def orderFromAnswers (s : Finset (Fin n × Fin n)) (a : Fin n → Fin n → Bool) :
    Equiv.Perm (Fin n) :=
  if h : ∃ σ : Equiv.Perm (Fin n), ∀ e ∈ s, decide (σ e.1 < σ e.2) = a e.1 e.2
  then h.choose else 1

/-- **The fallback of Section 9**: compare all edges and output the order they determine. -/
noncomputable def compareAll (G : SimpleGraph (Fin n)) : Alg (Fin n) (Equiv.Perm (Fin n)) :=
  askEdges G (orderFromAnswers (edgesOf G))

/-- The fallback has no random nodes. -/
theorem compareAll_fairBits (G : SimpleGraph (Fin n)) : (compareAll G).FairBits :=
  askEdges_fairBits G _

/-- The fallback compares adjacent vertices only. -/
theorem compareAll_legal (G : SimpleGraph (Fin n)) : (compareAll G).Legal G.Adj :=
  askEdges_legal G _

/-- The fallback makes at most `m` comparisons on every run. -/
theorem compareAll_maxCost_le (G : SimpleGraph (Fin n)) (o : Fin n → Fin n → Bool) :
    (compareAll G).maxCost o ≤ G.edgeSet.ncard :=
  askEdges_maxCost_le G _ o

/-- If consecutive vertices of `π` are adjacent, then `π` is the only order compatible with the
true directions of all edges. -/
theorem orderFromAnswers_eq {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : IsHamOrder G π) : orderFromAnswers (edgesOf G) (Alg.knowS (edgesOf G) (ord π)) = π := by
  classical
  have hk : ∀ e ∈ edgesOf G, Alg.knowS (edgesOf G) (ord π) e.1 e.2 = decide (π e.1 < π e.2) :=
    fun e he => knowS_edgesOf (ord π) (mem_edgesOf.1 he).1 (mem_edgesOf.1 he).2
  have hex : ∃ σ : Equiv.Perm (Fin n), ∀ e ∈ edgesOf G,
      decide (σ e.1 < σ e.2) = Alg.knowS (edgesOf G) (ord π) e.1 e.2 :=
    ⟨π, fun e he => (hk e he).symm⟩
  rw [orderFromAnswers, dite_eq_left hex]
  have hspec := hex.choose_spec
  set σ := hex.choose with hσ
  refine Repair.perm_unique π σ fun x y hxy => ?_
  have hadj : G.Adj x y := hπ x y hxy
  have hlt : π x < π y := Fin.lt_def.2 (by omega)
  rcases lt_trichotomy x y with h | h | h
  · -- the edge is stored as `(x, y)`, and its answer is `true`
    have he : (x, y) ∈ edgesOf G := mem_edgesOf.2 ⟨h, hadj⟩
    have h1 : decide (σ x < σ y) = decide (π x < π y) := (hspec (x, y) he).trans (hk (x, y) he)
    rw [decide_eq_true hlt] at h1
    exact of_decide_eq_true h1
  · exact absurd hlt (h ▸ lt_irrefl _)
  · -- the edge is stored as `(y, x)`, and its answer is `false`
    have he : (y, x) ∈ edgesOf G := mem_edgesOf.2 ⟨h, hadj.symm⟩
    have h1 : decide (σ y < σ x) = decide (π y < π x) := (hspec (y, x) he).trans (hk (y, x) he)
    rw [decide_eq_false (not_lt.2 hlt.le)] at h1
    have h2 : σ x ≤ σ y := not_lt.1 (of_decide_eq_false h1)
    exact lt_of_le_of_ne h2 fun heq => h.ne' (σ.injective heq)

/-- The fallback outputs `π` on every run, as consecutive vertices of `π` are adjacent. -/
theorem compareAll_outs {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)} (hπ : IsHamOrder G π) :
    ∀ a ∈ (compareAll G).outs (ord π), a = π := by
  intro a ha
  rw [compareAll, askEdges_outs, Set.mem_singleton_iff] at ha
  rw [ha, orderFromAnswers_eq hπ]

/-! ### The fallback of the prediction stage: the true directions -/

/-- The prediction that directs every edge as answered: the answer on `(x, y)` if `x < y`, and
the negation of the answer on `(y, x)` otherwise. -/
def dirsOf (a : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun x y => if x < y then a x y else !a y x

/-- **The fallback of the prediction stage**: compare all edges and output their directions. -/
noncomputable def compareAllDirs (G : SimpleGraph (Fin n)) :
    Alg (Fin n) (Fin n → Fin n → Bool) :=
  askEdges G dirsOf

theorem compareAllDirs_fairBits (G : SimpleGraph (Fin n)) : (compareAllDirs G).FairBits :=
  askEdges_fairBits G _

theorem compareAllDirs_legal (G : SimpleGraph (Fin n)) : (compareAllDirs G).Legal G.Adj :=
  askEdges_legal G _

theorem compareAllDirs_maxCost_le (G : SimpleGraph (Fin n)) (o : Fin n → Fin n → Bool) :
    (compareAllDirs G).maxCost o ≤ G.edgeSet.ncard :=
  askEdges_maxCost_le G _ o

/-- Directions read off from answers form a prediction. -/
theorem isPrediction_dirsOf (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Bool) :
    IsPrediction G (dirsOf a) := by
  intro x y hadj
  rcases lt_trichotomy x y with h | h | h
  · simp [dirsOf, h, not_lt.2 h.le]
  · exact absurd h hadj.ne
  · simp [dirsOf, h, not_lt.2 h.le]

/-- The true directions have no wrong edge, for every order `π`. -/
theorem numWrong_dirsOf (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    numWrong G (dirsOf (Alg.knowS (edgesOf G) (ord π))) π = 0 := by
  have hempty : {e : Fin n × Fin n | G.Adj e.1 e.2 ∧ π e.1 < π e.2 ∧
      dirsOf (Alg.knowS (edgesOf G) (ord π)) e.1 e.2 = false} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
    obtain ⟨hadj, hlt, hp⟩ := he
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · -- the edge is stored as `e`, and its answer is `true`
      have h1 : dirsOf (Alg.knowS (edgesOf G) (ord π)) e.1 e.2 = true := by
        rw [dirsOf, ite_eq_left h, knowS_edgesOf (ord π) h hadj, ord_eq_true]
        exact hlt
      rw [h1] at hp
      exact Bool.noConfusion hp
    · exact hadj.ne h
    · -- the edge is stored reversed, and its answer is `false`
      have h1 : dirsOf (Alg.knowS (edgesOf G) (ord π)) e.1 e.2 = true := by
        have h2 : ord π e.2 e.1 = false := by
          simp [ord, not_lt.2 hlt.le]
        rw [dirsOf, ite_eq_right (not_lt.2 h.le), knowS_edgesOf (ord π) h hadj.symm, h2]
        rfl
      rw [h1] at hp
      exact Bool.noConfusion hp
  rw [numWrong, hempty, Set.ncard_empty]

/-- The output of the fallback of the prediction stage is a prediction. -/
theorem compareAllDirs_isPrediction (G : SimpleGraph (Fin n)) (o : Fin n → Fin n → Bool) :
    ∀ p ∈ (compareAllDirs G).outs o, IsPrediction G p := by
  intro p hp
  rw [compareAllDirs, askEdges_outs, Set.mem_singleton_iff] at hp
  rw [hp]
  exact isPrediction_dirsOf G _

/-- The fallback of the prediction stage outputs the true directions, with no wrong edge. -/
theorem compareAllDirs_numWrong (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∀ p ∈ (compareAllDirs G).outs (ord π), numWrong G p π = 0 := by
  intro p hp
  rw [compareAllDirs, askEdges_outs, Set.mem_singleton_iff] at hp
  rw [hp]
  exact numWrong_dirsOf G π

end GenSort
