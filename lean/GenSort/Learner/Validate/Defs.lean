import GenSort.Learner.ValidateSpec
import GenSort.Tools.Depth
import GenSort.Learner.Validate.Prob

/-!
# The validation scheme (Section 6): definitions

The scheme has three stages.  Each stage draws its randomness with one `Alg.sample`, makes its
comparisons with `Alg.askSet`, and returns a *pure function* of the draws and of the answers:

* `VSys.stage1` (first validation) returns the representatives `rep : Grp → Option Nd`
  (`VSys.rep1`); `none` for a group with an empty list.
* `VSys.stage2` (second validation) returns the depth function of the graph on all nodes
  (`depth` of `VSys.A2`); the depth order `O` is `VSys.before`.
* `VSys.stage3` (deployment) returns the marks (`VSys.mark`).

Modelling choices, all invisible in the distribution of the output:

* Classes with an empty residual table are skipped: batch positions are indexed by
  `VSys.Idx = Σ a : NE, Fin (m a)`, where `NE` is the type of classes with a nonempty table.
* A peer is an element of `Option Grp`; the distribution `μ_v` (`VSys.peerN v`) is proportional
  to `lw` on `G_v` (`VSys.Gv v`), and it is the point mass at `none` if `G_v` has total weight
  zero (under `WF`: if `G_v` is empty).
* In the second validation every batch position draws a peer for *every* owner
  (`Fin n → Option Grp`) and uses only the peer of the owner of its cell.  This makes the pairs
  (cell, peers) of a class independent and identically distributed.
* The label of a node `ν` at an owner `v` is `posV a v ν`, where `a` is the function of the
  answers; `posAt o g ν = posV o (own g) ν`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GenSort

open Finset

/-- The comparison that tells whether a cell is positive. -/
def cpair {n : ℕ} (c : Cell n) : Fin n × Fin n := (c.2, c.1)

/-- The nodes whose labels a record of the second validation reads: the representative of its
group and the representative of its peer; nothing if the group has no representative. -/
def qnodes {Grp Nd : Type} [DecidableEq Nd] (rep : Grp → Option Nd) (g : Grp)
    (γ0 : Option Grp) : Finset Nd :=
  match rep g with
  | none => ∅
  | some ν => insert ν (γ0.bind rep).toFinset

namespace VSys

variable {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd]
variable (sys : VSys n Grp Nd)

/-! ### Labels -/

/-- The label of the node `ν` at the owner `v`, read from the answers `a`. -/
def posV (a : Fin n → Fin n → Bool) (v : Fin n) (ν : Nd) : Bool :=
  if sys.dir then a (sys.p ν) v else a v (sys.p ν)

/-- The comparison that reveals the label of `ν` at the owner `v`. -/
def vpair (v : Fin n) (ν : Nd) : Fin n × Fin n :=
  if sys.dir then (sys.p ν, v) else (v, sys.p ν)

theorem posAt_eq_posV (a : Fin n → Fin n → Bool) (g : Grp) (ν : Nd) :
    sys.posAt a g ν = sys.posV a (sys.own g) ν := rfl

theorem posV_eq_vpair (a : Fin n → Fin n → Bool) (v : Fin n) (ν : Nd) :
    sys.posV a v ν = a (sys.vpair v ν).1 (sys.vpair v ν).2 := by
  unfold posV vpair
  split_ifs <;> rfl

/-! ### Depth orders -/

/-- `ν` comes strictly before `ν'` in the depth order of the depth function `dp`: decreasing
depth, ties broken by `key`. -/
def before (dp : Nd → ℕ) (ν ν' : Nd) : Prop :=
  dp ν' < dp ν ∨ (dp ν = dp ν' ∧ sys.key ν < sys.key ν')

/-- The sorting key of the depth order: `before dp ν ν'` iff `okey dp ν < okey dp ν'`. -/
def okey (dp : Nd → ℕ) (ν : Nd) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual (dp ν), sys.key ν)

/-- The first node of a list in the depth order; `none` for an empty list. -/
def first (dp : Nd → ℕ) (S : Finset Nd) : Option Nd := S.toList.argmin (sys.okey dp)

/-! ### Batches -/

/-- The classes with a nonempty residual table; the other classes are skipped. -/
abbrev NE : Type := {i : Fin sys.K // (sys.F i).Nonempty}

/-- The batch positions: a class and an index below its batch size. -/
abbrev Idx : Type := Σ a : sys.NE, Fin (sys.m a.1)

/-- A uniform cell of a class, with natural weights. -/
def clsN (a : sys.NE) : NDist (Cell n) := NDist.uniformOn (sys.F a.1) a.2

/-- A uniform cell of a class. -/
def clsD (a : sys.NE) : Dist (Cell n) := Dist.uniformOn (sys.F a.1) a.2

/-- One batch for every class, with natural weights. -/
def batchN : NDist (sys.Idx → Cell n) := NDist.pi fun x => sys.clsN x.1

/-- One batch for every class: independent uniform cells. -/
def batchD : Dist (sys.Idx → Cell n) := Dist.pi fun x => sys.clsD x.1

/-- The comparisons of the cells of the batches. -/
def cellPairs (c : sys.Idx → Cell n) : Finset (Fin n × Fin n) := univ.image fun x => cpair (c x)

/-- The records: the batch positions whose cell is positive. -/
def recs (a : Fin n → Fin n → Bool) (c : sys.Idx → Cell n) : Finset sys.Idx :=
  univ.filter fun x => cellPos a (c x) = true

/-! ### First validation -/

/-- The arcs of a group: from each positive node of its list to each negative one. -/
def arcsOf (a : Fin n → Fin n → Bool) (g : Grp) : Finset (Nd × Nd) :=
  ((sys.S g) ×ˢ (sys.S g)).filter fun e =>
    sys.posV a (sys.own g) e.1 = true ∧ sys.posV a (sys.own g) e.2 = false

/-- The arcs added by a cell `c` of class `i` in the first validation: those of its group if it
is a record. -/
def recArcs (a1 a2 : Fin n → Fin n → Bool) (i : Fin sys.K) (c : Cell n) : Finset (Nd × Nd) :=
  if cellPos a1 c = true then sys.arcsOf a2 (sys.grp i c) else ∅

/-- The graph of the arcs added by the records of class `i` in the first validation. -/
def A1 (a1 a2 : Fin n → Fin n → Bool) (b : sys.Idx → Cell n) (i : Fin sys.K) :
    Finset (Nd × Nd) :=
  if h : (sys.F i).Nonempty then
    univ.biUnion fun k : Fin (sys.m i) => sys.recArcs a1 a2 i (b ⟨⟨i, h⟩, k⟩)
  else ∅

/-- The representative of a group: the first node of its list in the depth order of the graph
of its class. -/
def rep1 (a1 a2 : Fin n → Fin n → Bool) (b : sys.Idx → Cell n) (g : Grp) : Option Nd :=
  sys.first (depth (sys.A1 a1 a2 b (sys.cls g))) (sys.S g)

/-- The comparisons that read the lists of the groups of the records `R`. -/
def listPairs (R : Finset sys.Idx) (b : sys.Idx → Cell n) : Finset (Fin n × Fin n) :=
  R.biUnion fun x =>
    (sys.S (sys.grp x.1.1 (b x))).image (sys.vpair (sys.own (sys.grp x.1.1 (b x))))

/-- **First validation.**  Draw a batch for every class, compare its cells, read the lists of
the groups of the records, and return the representatives. -/
def stage1 : Alg (Fin n) (Grp → Option Nd) :=
  Alg.sample sys.batchN >>= fun b =>
  Alg.askSet (sys.cellPairs b) >>= fun a1 =>
  Alg.askSet (sys.listPairs (sys.recs a1 b) b) >>= fun a2 =>
  pure (sys.rep1 a1 a2 b)

/-! ### Peers -/

/-- `G_v`: the groups with owner `v` and a nonempty list. -/
def Gv (v : Fin n) : Finset Grp := univ.filter fun g => sys.own g = v ∧ (sys.S g).Nonempty

/-- `L_v`: the total weight of `G_v`. -/
def Lv (v : Fin n) : ℕ := ∑ g ∈ sys.Gv v, sys.lw g

/-- `μ_v`, with natural weights: a peer of the owner `v` is a group of `G_v` drawn with
probability proportional to `lw`; it is `none` if `G_v` has total weight zero. -/
def peerN (v : Fin n) : NDist (Option Grp) where
  w γ := match γ with
    | some g => if g ∈ sys.Gv v then sys.lw g else 0
    | none => if sys.Lv v = 0 then 1 else 0
  pos := by
    rw [Fintype.sum_option]
    by_cases h : sys.Lv v = 0
    · simp [h]
    · have h1 : ∑ g, (if g ∈ sys.Gv v then sys.lw g else 0) = sys.Lv v := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      simp only [h, ite_false, zero_add]
      rw [h1]
      omega

/-- `μ_v`. -/
def peerD (v : Fin n) : Dist (Option Grp) := (sys.peerN v).toDist

/-! ### Second validation -/

/-- A cell of a class together with a peer for every owner, with natural weights. -/
def pairN (a : sys.NE) : NDist (Cell n × (Fin n → Option Grp)) :=
  (sys.clsN a).prod (NDist.pi sys.peerN)

/-- A uniform cell of a class together with an independent peer for every owner. -/
def pairD (a : sys.NE) : Dist (Cell n × (Fin n → Option Grp)) :=
  (sys.clsD a).prod (Dist.pi sys.peerD)

/-- One batch of pairs (cell, peers) for every class, with natural weights. -/
def batch2N : NDist (sys.Idx → Cell n × (Fin n → Option Grp)) := NDist.pi fun x => sys.pairN x.1

/-- One batch of pairs (cell, peers) for every class. -/
def batch2D : Dist (sys.Idx → Cell n × (Fin n → Option Grp)) := Dist.pi fun x => sys.pairD x.1

/-- The arc of a group `g` with representative `ν` and of a peer `γ0` with representative `ν'`:
`ν → ν'` if `ν` is positive and `ν'` is negative at the owner of `g`. -/
def pairArc (a : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (g : Grp) (γ0 : Option Grp) :
    Finset (Nd × Nd) :=
  univ.filter fun e =>
    rep g = some e.1 ∧ γ0.bind rep = some e.2 ∧
      sys.posV a (sys.own g) e.1 = true ∧ sys.posV a (sys.own g) e.2 = false

/-- The arc added by a pair (cell of class `i`, peers) in the second validation, if the cell is
a record. -/
def arc2 (a3 a4 : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (i : Fin sys.K)
    (ζ : Cell n × (Fin n → Option Grp)) : Finset (Nd × Nd) :=
  if cellPos a3 ζ.1 = true then
    sys.pairArc a4 rep (sys.grp i ζ.1) (ζ.2 (sys.own (sys.grp i ζ.1)))
  else ∅

/-- The arcs added by the pairs of one class in the second validation. -/
def clsArcs2 (a3 a4 : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (i : Fin sys.K) {M : ℕ}
    (e : Fin M → Cell n × (Fin n → Option Grp)) : Finset (Nd × Nd) :=
  univ.biUnion fun k => sys.arc2 a3 a4 rep i (e k)

/-- The graph of the second validation, on all nodes. -/
def A2 (a3 a4 : Fin n → Fin n → Bool) (rep : Grp → Option Nd)
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) : Finset (Nd × Nd) :=
  univ.biUnion fun a : sys.NE => sys.clsArcs2 a3 a4 rep a.1 fun k => z ⟨a, k⟩

/-- The comparisons of the records `R` of the second validation with the representatives. -/
def repPairs (rep : Grp → Option Nd) (R : Finset sys.Idx)
    (z : sys.Idx → Cell n × (Fin n → Option Grp)) : Finset (Fin n × Fin n) :=
  R.biUnion fun x =>
    (qnodes rep (sys.grp x.1.1 (z x).1) ((z x).2 (sys.own (sys.grp x.1.1 (z x).1)))).image
      (sys.vpair (sys.own (sys.grp x.1.1 (z x).1)))

/-- **Second validation.**  Draw a batch of pairs (cell, peers) for every class, compare the
cells, compare the owner of every record with the representatives of its group and of its peer,
and return the depths of the resulting graph. -/
def stage2 (rep : Grp → Option Nd) : Alg (Fin n) (Nd → ℕ) :=
  Alg.sample sys.batch2N >>= fun z =>
  Alg.askSet (sys.cellPairs fun x => (z x).1) >>= fun a3 =>
  Alg.askSet (sys.repPairs rep (sys.recs a3 fun x => (z x).1) z) >>= fun a4 =>
  pure (depth (sys.A2 a3 a4 rep z))

/-! ### Deployment -/

/-- `h` peers for every owner, with natural weights. -/
def deployN (h : ℕ) : NDist (Fin n → Fin h → Option Grp) := NDist.pi fun v => (sys.peerN v).iid h

/-- `h` independent peers for every owner. -/
def deployD (h : ℕ) : Dist (Fin n → Fin h → Option Grp) := Dist.pi fun v => (sys.peerD v).iid h

/-- The comparisons of the deployment: every owner with the representatives of its peers. -/
def deployPairs (rep : Grp → Option Nd) {h : ℕ} (δ : Fin n → Fin h → Option Grp) :
    Finset (Fin n × Fin n) :=
  univ.biUnion fun v => univ.biUnion fun j => ((δ v j).bind rep).toFinset.image (sys.vpair v)

/-- A group is marked if it has a representative that comes, in the depth order, strictly
before the representative of every peer of its owner whose representative is negative. -/
def marked (a : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (dp : Nd → ℕ) {h : ℕ}
    (δ : Fin n → Fin h → Option Grp) (g : Grp) : Prop :=
  ∃ ν, rep g = some ν ∧ ∀ (j : Fin h) (ν' : Nd), (δ (sys.own g) j).bind rep = some ν' →
    sys.posV a (sys.own g) ν' = false → sys.before dp ν ν'

open Classical in
/-- The marks, as a function. -/
def mark (a : Fin n → Fin n → Bool) (rep : Grp → Option Nd) (dp : Nd → ℕ) {h : ℕ}
    (δ : Fin n → Fin h → Option Grp) (g : Grp) : Bool :=
  decide (sys.marked a rep dp δ g)

/-- **Deployment.**  Draw `h` peers for every owner, compare the owner with their
representatives, and return the marks. -/
def stage3 (rep : Grp → Option Nd) (dp : Nd → ℕ) (h : ℕ) : Alg (Fin n) (Grp → Bool) :=
  Alg.sample (sys.deployN h) >>= fun δ =>
  Alg.askSet (sys.deployPairs rep δ) >>= fun a5 =>
  pure (sys.mark a5 rep dp δ)

end VSys

/-- **The validation scheme** of Section 6: first validation, second validation, and deployment
with `h` peers per owner.  It returns the set of marked groups. -/
def validate {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd]
    [DecidableEq Nd] (sys : VSys n Grp Nd) (h : ℕ) : Alg (Fin n) (Grp → Bool) :=
  sys.stage1 >>= fun rep => sys.stage2 rep >>= fun dp => sys.stage3 rep dp h

end GenSort
