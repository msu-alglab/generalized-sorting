import GenSort.Predict.Defs
import GenSort.Core.Pi
import GenSort.Learner.TrainSpec
import GenSort.Learner.ValidateSpec
import GenSort.Learner.FitSpec

/-!
# A round of the learner (Sections 4 and 7): definitions

The learner is assembled from four components, which are parameters here and are instantiated
at the very end: the fit (`fit`), the construction of copies (`tab`), the training of a class
(`train`) and the validation scheme (`validate`).

A `Round` is the data of one round: the number of rounds `J`, the index `j`, and the state at
the start.  Classes are indexed by `i = |s_e| ∈ {0, …, I}` with `I = ⌊(J - j)/8⌋`.
-/

namespace GenSort

variable {n : ℕ}

/-- The data of a round: the number of rounds, the round index, and the state at its start. -/
structure Round (n : ℕ) where
  /-- The number of rounds of the prediction stage. -/
  J : ℕ
  /-- The index of this round. -/
  j : ℕ
  /-- The state at the start of the round. -/
  st : PState n

/-- The label that an order `P` (a position map) gives to an edge: `true` iff `P` puts the first
endpoint before the second. -/
def plab (P : Equiv.Perm (Fin n)) (e : Edge n) : Bool := ord P e.1 e.2

/-- An edge as a cell: oriented so that `P` puts the left endpoint before the right one. -/
def orient (P : Equiv.Perm (Fin n)) (e : Edge n) : Cell n := if plab P e then e else e.swap

/-- The output used for classes that are not trained. -/
def dummyOut : TrainOut n := ⟨false, [], fun _ => false, ∅⟩

namespace Round

variable (c : Round n)

/-- The largest class index, `⌊A_j⌋ = ⌊(J - j)/8⌋`. -/
def I : ℕ := (c.J - c.j) / 8

/-- The number of classes. -/
def K : ℕ := c.I + 1

/-- The class of an edge: `|s_e|`. -/
def cls (e : Edge n) : ℕ := (c.st.score e).natAbs

/-- The heavy label `z_e = -sgn s_e` (and `+1` for `s_e = 0`): the edge has weight `t` if its true
label is `z_e` and weight `a` otherwise. -/
def zlab (e : Edge n) : Bool := decide (c.st.score e ≤ 0)

/-- Natural-number weights proportional to the light weights `a_i`. -/
def aN (i : ℕ) : ℕ := 32 ^ (8 * i) * 33 ^ (8 * (c.I - i))

/-- The light weight `a_i = e^{-η (A_j + i)} = c^{-(J - j) - 8i}` of class `i`. -/
noncomputable def aR (i : ℕ) : ℝ := cc ^ (-((c.J : ℤ) - c.j) - 8 * (i : ℤ))

/-- The heavy weight `t_i = e^{-η (A_j - i)} = c^{-(J - j) + 8i}` of class `i`. -/
noncomputable def tR (i : ℕ) : ℝ := cc ^ (-((c.J : ℤ) - c.j) + 8 * (i : ℤ))

/-- The live edges of class `i` on which the fitted order goes against the heavy label: the
edges of the residual table of class `i`. -/
def resid (P : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Edge n) :=
  c.st.live.filter fun e => c.cls e = i ∧ plab P e ≠ c.zlab e

/-- The residual table `F_i` of class `i`, as a set of cells. -/
def Fc (P : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Cell n) := (c.resid P i).image (orient P)

/-- The votes: the fitted label, flipped on the cells of the given flip sets. -/
def votes (P : Equiv.Perm (Fin n)) (flips : Fin c.K → Finset (Cell n)) : Edge n → Bool := fun e =>
  if h : c.cls e < c.K then
    if e ∈ c.resid P (c.cls e) ∧ orient P e ∈ flips ⟨c.cls e, h⟩ then !plab P e else plab P e
  else plab P e

/-- Groups and nodes of the two systems: a class and a copy. -/
abbrev GN : Type := Fin c.K × Copy n

/-- Distinct identifiers of the nodes. -/
def nodeKey (ν : c.GN) : ℕ := (ν.1.val * n + ν.2.1.val) * n + ν.2.2.val

section Components

variable (tab : Finset (Cell n) → Table n)

/-- The residual table of class `i` with its copies. -/
def T (P : Equiv.Perm (Fin n)) (i : ℕ) : Table n := tab (c.Fc P i)

/-- A class is treated by a correction if its table is nonempty and its capacity is at least
`D*`. -/
def treated (P : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  (c.Fc P i).Nonempty ∧ Dstar ≤ (c.T tab P i).D

/-- The batch size `m_i = ⌊f_i √t_i / D_i⌋`. -/
noncomputable def mB (P : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  ⌊((c.Fc P i).card : ℝ) * Real.sqrt (c.tR i) / (c.T tab P i).D⌋₊

/-- The classes of the two systems: treated and complete. -/
def active (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) (i : Fin c.K) : Prop :=
  c.treated tab P i ∧ (outs i).complete = true

open Classical in
/-- **The mark system `M`** (Section 7.1).  Groups: the left copies; owner: the vertex of the
copy; weight: `a_i` times the number of cells; nodes: the retained stars; `◁` is `π`. -/
noncomputable def sysM (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) :
    VSys n c.GN c.GN where
  K := c.K
  F i := c.Fc P i
  m i := if c.active tab P outs i then c.mB tab P i else 0
  grp i cell := (i, (c.T tab P i).head cell)
  cls g := g.1
  own g := g.2.1
  lw g := c.aN g.1 *
    ((c.T tab P g.1).F.filter fun cell => (c.T tab P g.1).head cell = g.2).card
  S g := if c.active tab P outs g.1 then
      ((outs g.1).ret.toFinset.filter fun v => g.2 ∈ (c.T tab P g.1).N v).image fun v => (g.1, v)
    else ∅
  p ν := ν.2.1
  key := c.nodeKey
  dir := true

open Classical in
/-- **The flag system `F`** (Section 7.1).  Groups: the stars; owner: the vertex of the star;
weight: `a_i` times the number of cells; nodes: the pilots among the heads of the star; `◁` is
the reverse of `π`. -/
noncomputable def sysF (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n) :
    VSys n c.GN c.GN where
  K := c.K
  F i := c.Fc P i
  m i := if c.active tab P outs i then c.mB tab P i else 0
  grp i cell := (i, (c.T tab P i).star cell)
  cls g := g.1
  own g := g.2.1
  lw g := c.aN g.1 *
    ((c.T tab P g.1).F.filter fun cell => (c.T tab P g.1).star cell = g.2).card
  S g := if c.active tab P outs g.1 then
      (((c.T tab P g.1).N g.2).filter fun x => (outs g.1).pilots x = true).image fun x => (g.1, x)
    else ∅
  p ν := ν.2.1
  key := c.nodeKey
  dir := false

open Classical in
/-- The cells flipped in class `i`: in a treated complete class, the cells chosen by the rank
correction, the cells of the left copies marked by `M`, and the cells of the stars marked by
`F`; nothing in the other classes. -/
noncomputable def flip (P : Equiv.Perm (Fin n)) (outs : Fin c.K → TrainOut n)
    (mM mF : c.GN → Bool) (i : Fin c.K) : Finset (Cell n) :=
  if c.active tab P outs i then
    (outs i).rankFlip
      ∪ ((c.Fc P i).filter fun cell => mM (i, (c.T tab P i).head cell) = true)
      ∪ ((c.Fc P i).filter fun cell => mF (i, (c.T tab P i).star cell) = true)
  else ∅

variable (fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n)))
  (train : Table n → ℕ → Alg (Fin n) (TrainOut n))
  (validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
    VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool))

open Classical in
/-- The part of a round after the fit (steps L2–L4 of Section 7.2), for a fitted order `P`. -/
noncomputable def afterFit (P : Equiv.Perm (Fin n)) : Alg (Fin n) (Edge n → Bool) :=
  Alg.piFin c.K (fun i =>
      if c.treated tab P i then train (c.T tab P i) (c.mB tab P i) else pure dummyOut) >>= fun outs =>
  validate c.GN c.GN (c.sysM tab P outs) hPeers >>= fun mM =>
  validate c.GN c.GN (c.sysF tab P outs) hPeers >>= fun mF =>
  pure (c.votes P (c.flip tab P outs mM mF))

/-- **The learner of Section 7.2**, for one round: fit, train every treated class, run the
validation scheme for marks and for flags, and vote. -/
noncomputable def learnerRound : Alg (Fin n) (Edge n → Bool) :=
  fit c.st.live (fun e => c.aN (c.cls e)) >>= fun P => c.afterFit tab train validate P

end Components

end Round

/-- The learner assembled from its four components. -/
noncomputable def learnerOf (tab : Finset (Cell n) → Table n)
    (fit : Finset (Fin n × Fin n) → (Fin n × Fin n → ℕ) → Alg (Fin n) (Equiv.Perm (Fin n)))
    (train : Table n → ℕ → Alg (Fin n) (TrainOut n))
    (validate : ∀ (Grp Nd : Type) [Fintype Grp] [DecidableEq Grp] [Fintype Nd] [DecidableEq Nd],
      VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool))
    (J : ℕ) : Learner n :=
  fun j st => (Round.mk J j st).learnerRound tab fit train validate

end GenSort
