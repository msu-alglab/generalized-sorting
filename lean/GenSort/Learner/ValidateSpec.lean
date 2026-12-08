import GenSort.Learner.Table

/-!
# Systems and what the validation scheme must satisfy (Section 6)

A *system* is the abstract input of the validation scheme: classes with their residual tables
and batch sizes, groups of cells with owners, weights and lists of candidate nodes.  The scheme
marks groups; `ValidateSpec` states Lemma 6.1 and Lemma 6.2 for it.
-/

namespace GenSort

/-- A system (Section 6).  `Grp` is the type of groups, `Nd` the type of nodes. -/
structure VSys (n : ℕ) (Grp Nd : Type) where
  /-- The number of classes; classes are indexed by `Fin K`. -/
  K : ℕ
  /-- The residual table of each class. -/
  F : Fin K → Finset (Cell n)
  /-- The batch size of each class. -/
  m : Fin K → ℕ
  /-- The group `g(c)` of a cell of class `i`. -/
  grp : Fin K → Cell n → Grp
  /-- The class of a group. -/
  cls : Grp → Fin K
  /-- The owner of a group. -/
  own : Grp → Fin n
  /-- The weight of a group, as a natural number (weights matter up to a common factor). -/
  lw : Grp → ℕ
  /-- The list of nodes of a group. -/
  S : Grp → Finset Nd
  /-- The vertex of a node. -/
  p : Nd → Fin n
  /-- Identifiers of the nodes, for breaking ties in depth orders. -/
  key : Nd → ℕ
  /-- `true`: the order `◁` is the hidden order `π`; `false`: its reverse. -/
  dir : Bool

namespace VSys

variable {n : ℕ} {Grp Nd : Type} (sys : VSys n Grp Nd)

/-- The label of the node `ν` at the group `g`: positive (`true`) if `p ν ◁ own g`.  One
comparison between the owner and the vertex of the node reveals it. -/
def posAt (o : Fin n → Fin n → Bool) (g : Grp) (ν : Nd) : Bool :=
  if sys.dir then o (sys.p ν) (sys.own g) else o (sys.own g) (sys.p ν)

/-- A group is ideally marked if some node of its list is positive at it. -/
def ideal (o : Fin n → Fin n → Bool) (g : Grp) : Prop :=
  ∃ ν ∈ sys.S g, sys.posAt o g ν = true

/-- The positive cells of class `i`. -/
def B (o : Fin n → Fin n → Bool) (i : Fin sys.K) : Finset (Cell n) :=
  (sys.F i).filter fun c => cellPos o c = true

/-- The nodes of class `i`: those in the lists of the groups of class `i`.  `K_i` is their
number. -/
def U [Fintype Grp] [DecidableEq Nd] (i : Fin sys.K) : Finset Nd :=
  (Finset.univ.filter fun g => sys.cls g = i).biUnion sys.S

/-- Well-formedness of a system with respect to an adjacency relation. -/
structure WF (adj : Fin n → Fin n → Prop) : Prop where
  /-- The group of a cell of class `i` has class `i`. -/
  grp_cls : ∀ i, ∀ c ∈ sys.F i, sys.cls (sys.grp i c) = i
  /-- Cells are edges. -/
  F_adj : ∀ i, ∀ c ∈ sys.F i, adj c.2 c.1
  /-- The owner of a group is adjacent to the vertex of every node of its list. -/
  S_adj : ∀ g, ∀ ν ∈ sys.S g, adj (sys.own g) (sys.p ν) ∧ adj (sys.p ν) (sys.own g)
  /-- The vertex of a node of a list differs from the owner. -/
  S_ne : ∀ g, ∀ ν ∈ sys.S g, sys.p ν ≠ sys.own g
  /-- Identifiers are distinct. -/
  key_inj : Function.Injective sys.key
  /-- Groups with a nonempty list have positive weight. -/
  lw_pos : ∀ g, (sys.S g).Nonempty → 0 < sys.lw g

end VSys

open Classical in
/-- The requirements on the validation scheme: `validate sys h` runs the first validation, the
second validation and the deployment with `h` peers per owner, and returns the set of marked
groups. -/
structure ValidateSpec {n : ℕ} {Grp Nd : Type} [Fintype Grp] [DecidableEq Grp] [Fintype Nd]
    [DecidableEq Nd] (validate : VSys n Grp Nd → ℕ → Alg (Fin n) (Grp → Bool)) : Prop where
  /-- The scheme only compares cells, and owners with the vertices of nodes of their lists. -/
  legal : ∀ (sys : VSys n Grp Nd) (h : ℕ) (adj : Fin n → Fin n → Prop), sys.WF adj →
    (validate sys h).Legal adj
  /-- **Lemma 6.1 (a), (b).**  The marked groups that are not ideally marked have expected
  total weight at most `1/(h + 1)` of the weight of the groups with nonempty lists. -/
  light : ∀ (sys : VSys n Grp Nd) (h : ℕ) (adj : Fin n → Fin n → Prop), sys.WF adj →
    ∀ π : Equiv.Perm (Fin n),
    (validate sys h).E (ord π) (fun mk =>
        ∑ g, if mk g = true ∧ ¬ sys.ideal (ord π) g then (sys.lw g : ℝ) else 0)
      ≤ (∑ g, if (sys.S g).Nonempty then (sys.lw g : ℝ) else 0) / (h + 1)
  /-- **Lemma 6.1 (c).**  For every class `i`, the expected number of positive cells whose
  group is ideally marked but not marked is at most `(h + 1) f_i K_i / (m_i + 1)`. -/
  heavy : ∀ (sys : VSys n Grp Nd) (h : ℕ) (adj : Fin n → Fin n → Prop), sys.WF adj →
    ∀ (π : Equiv.Perm (Fin n)) (i : Fin sys.K),
    (validate sys h).E (ord π) (fun mk =>
        (((sys.B (ord π) i).filter fun c =>
          sys.ideal (ord π) (sys.grp i c) ∧ mk (sys.grp i c) = false).card : ℝ))
      ≤ (h + 1) * (sys.F i).card * (sys.U i).card / (sys.m i + 1)
  /-- **Lemma 6.2.**  The scheme makes at most `4 ∑ m_i + h n` comparisons apart from reading
  the lists, which costs at most `∑_i (m_i / f_i) ∑_{c ∈ F_i} |S_{g(c)}|` in expectation. -/
  cost : ∀ (sys : VSys n Grp Nd) (h : ℕ) (adj : Fin n → Fin n → Prop), sys.WF adj →
    ∀ π : Equiv.Perm (Fin n),
    (validate sys h).cost (ord π)
      ≤ 4 * ∑ i, (sys.m i : ℝ) + h * n
        + ∑ i, (sys.m i : ℝ) / (sys.F i).card * ∑ c ∈ sys.F i, ((sys.S (sys.grp i c)).card : ℝ)

end GenSort
