import GenSort.Statements
import GenSort.Repair.Machine
import GenSort.Repair.Records

/-!
# Algorithm R (Section 8): definitions

The state of Algorithm R, one iteration as a step of a deterministic machine (`plan`, `rstep`),
and the algorithm `GenSort.repair` itself.

Encoding choices (all faithful to the paper's algorithm):

* `N_u = Nset G p u` is the set of neighbours that the prediction puts before `u`.
* The order of `N_u` is given by keys `k1 u : Fin n → ℕ`, and the order of the pairs of `N_u` by
  keys `k2 u : Fin n × Fin n → ℕ`; the unordered pair `{x, y}` is the ordered pair `(x, y)` with
  `x < y`.  In `repair` the keys are the positions in uniformly random orders of all vertices
  and of all pairs of vertices, one per vertex `u`, drawn independently up front.
* A witness is a pair `q`: `(x, x)` stands for `{x}` and `(x, y)` with `x < y` for `{x, y}`.
  The witness `q` is expired when `q.1` and `q.2` are in `A` and equal or joined by a recorded
  path inside `A`; for `(x, x)` this says `x ∈ A`.  Expired witnesses are not erased from the
  state; a vertex is *active* (silenced) when it has a witness that is not expired.  Expiry is
  monotone, so this is the same as emptying expired witnesses in step R1.
* Every iteration has the same shape (`Act`): a vertex `u`, a list `qs` of elements `x` of `T_u`
  for which `Before(u, x)` is asked, and the state `keep` reached if none of them follows `u`.
  If some of them follow `u`, exactly those are removed from `T_u`.
-/

namespace GenSort

namespace Repair

variable {n : ℕ}

/-! ### Paths inside `A` -/

/-- `x ≺_A y`: a path of edges of `E` inside `A` leads from `x` to `y`. -/
def ltOn (A : Finset (Fin n)) (E : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  Relation.TransGen fun a b => a ∈ A ∧ b ∈ A ∧ E a b

/-- `x` and `y` are in `A` and are equal or comparable under `≺_A`. -/
def cmpOn (A : Finset (Fin n)) (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  x ∈ A ∧ y ∈ A ∧ (x = y ∨ ltOn A E x y ∨ ltOn A E y x)

theorem ltOn_mono {A A' : Finset (Fin n)} {E E' : Fin n → Fin n → Prop}
    (h : ∀ a b, a ∈ A → b ∈ A → E a b → a ∈ A' ∧ b ∈ A' ∧ E' a b) {x y : Fin n}
    (hxy : ltOn A E x y) : ltOn A' E' x y :=
  Relation.TransGen.mono (fun a b hab => h a b hab.1 hab.2.1 hab.2.2) x y hxy

theorem cmpOn_mono {A A' : Finset (Fin n)} {E E' : Fin n → Fin n → Prop}
    (h : ∀ a b, a ∈ A → b ∈ A → E a b → a ∈ A' ∧ b ∈ A' ∧ E' a b) (hA : A ⊆ A') {x y : Fin n}
    (hxy : cmpOn A E x y) : cmpOn A' E' x y := by
  obtain ⟨hx, hy, h3⟩ := hxy
  refine ⟨hA hx, hA hy, ?_⟩
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3
  · exact Or.inr (Or.inl (ltOn_mono h h3))
  · exact Or.inr (Or.inr (ltOn_mono h h3))

theorem cmpOn_symm {A : Finset (Fin n)} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : cmpOn A E x y) : cmpOn A E y x := by
  obtain ⟨hx, hy, h3⟩ := h
  refine ⟨hy, hx, ?_⟩
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3.symm
  · exact Or.inr (Or.inr h3)
  · exact Or.inr (Or.inl h3)

theorem cmpOn_self {A : Finset (Fin n)} {E : Fin n → Fin n → Prop} {x : Fin n} :
    cmpOn A E x x ↔ x ∈ A :=
  ⟨fun h => h.1, fun h => ⟨h, h, Or.inl rfl⟩⟩

/-! ### The state -/

open Classical in
/-- `N_u`: the neighbours that the prediction puts before `u`. -/
noncomputable def Nset (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => G.Adj x u ∧ p x u = true

theorem mem_Nset {G : SimpleGraph (Fin n)} {p : Fin n → Fin n → Bool} {u x : Fin n} :
    x ∈ Nset G p u ↔ G.Adj x u ∧ p x u = true := by
  simp [Nset]

/-- The state of Algorithm R. -/
structure RState (n : ℕ) where
  /-- the admitted vertices -/
  A : Finset (Fin n)
  /-- the recorded directed edges -/
  R : Finset (Fin n × Fin n)
  /-- the sets `T_u` -/
  T : Fin n → Finset (Fin n)
  /-- the witnesses `Q_u`; `(x, x)` stands for `{x}` -/
  Q : Fin n → Option (Fin n × Fin n)

namespace RState

/-- The recorded edges as a relation. -/
def rel (st : RState n) : Fin n → Fin n → Prop := fun a b => (a, b) ∈ st.R

/-- `x ≺_A y`: a path of recorded edges inside `A` leads from `x` to `y`. -/
def lt (st : RState n) : Fin n → Fin n → Prop := ltOn st.A st.rel

/-- `x` and `y` are in `A` and equal or comparable under `≺_A`. -/
def cmp (st : RState n) : Fin n → Fin n → Prop := cmpOn st.A st.rel

/-- `u` has a witness that is not expired. -/
def active (st : RState n) (u : Fin n) : Prop := ∃ q, st.Q u = some q ∧ ¬ st.cmp q.1 q.2

/-- `T_u` is a chain in `A`. -/
def chain (st : RState n) (u : Fin n) : Prop := ∀ x ∈ st.T u, ∀ y ∈ st.T u, st.cmp x y

/-- `x` is a last element of `T_u`. -/
def HasLast (st : RState n) (u x : Fin n) : Prop := x ∈ st.T u ∧ ∀ y ∈ st.T u, y = x ∨ st.lt y x

open Classical in
/-- The last element of `T_u`, as a list of length at most one. -/
noncomputable def lastL (st : RState n) (u : Fin n) : List (Fin n) :=
  if h : ∃ x, st.HasLast u x then [h.choose] else []

open Classical in
/-- The pairs of elements of `T_u` that are not comparable. -/
noncomputable def cands (st : RState n) (u : Fin n) : Finset (Fin n × Fin n) :=
  (st.T u ×ˢ st.T u).filter fun q => q.1 < q.2 ∧ ¬ st.cmp q.1 q.2

/-- The set `Q` of step R3: the first element of `T_u \ A` in the order of `N_u` if there is
one, else the first pair of elements of `T_u`, in the order of the pairs, that is not
comparable. -/
noncomputable def pick (k1 : Fin n → Fin n → ℕ) (k2 : Fin n → Fin n × Fin n → ℕ)
    (st : RState n) (u : Fin n) : Fin n × Fin n :=
  if (st.T u \ st.A).Nonempty then
    (argminOn (k1 u) (st.T u \ st.A) u, argminOn (k1 u) (st.T u \ st.A) u)
  else argminOn (k2 u) (st.cands u) (u, u)

/-- Remove the elements of `D` from `T_u`. -/
def remove (st : RState n) (u : Fin n) (D : Finset (Fin n)) : RState n :=
  { st with T := Function.update st.T u (st.T u \ D) }

/-- Set `Q_u = q`. -/
def store (st : RState n) (u : Fin n) (q : Fin n × Fin n) : RState n :=
  { st with Q := Function.update st.Q u (some q) }

/-- Record `x → u` for all `x ∈ T_u` and `u → x` for all `x ∈ N_u \ T_u`, and add `u` to `A`. -/
noncomputable def admit (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) (st : RState n)
    (u : Fin n) : RState n :=
  { st with
    A := insert u st.A
    R := st.R ∪ (st.T u).image (fun x => (x, u)) ∪ (Nset G p u \ st.T u).image (fun x => (u, x)) }

end RState

/-- The elements of a witness, as the list of elements to compare with `u`. -/
def wl (q : Fin n × Fin n) : List (Fin n) := if q.1 = q.2 then [q.1] else [q.1, q.2]

/-- One iteration: ask `Before(u, x)` for the elements `x` of `qs`; remove from `T_u` those
that follow `u`; if there are none, move to the state `keep`. -/
structure Act (n : ℕ) where
  /-- the vertex treated -/
  u : Fin n
  /-- the elements compared with `u` -/
  qs : List (Fin n)
  /-- the state reached if no element is removed -/
  keep : RState n

/-- The elements of `qs` that follow `u` according to the answers `a`. -/
def Act.hits (act : Act n) (a : Fin n → Fin n → Bool) : List (Fin n) :=
  act.qs.filter fun z => a act.u z

/-- The state after the iteration, given the answers `a`. -/
def Act.next (act : Act n) (st : RState n) (a : Fin n → Fin n → Bool) : RState n :=
  if act.hits a = [] then act.keep else st.remove act.u (act.hits a).toFinset

section Plan

variable (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)
  (k1 : Fin n → Fin n → ℕ) (k2 : Fin n → Fin n × Fin n → ℕ)

open Classical in
/-- Steps R1–R3: choose the vertex `u ∉ A` of least identifier without an unexpired witness.
If `T_u` is a chain in `A` (R2), compare `u` with its last element, if any, and otherwise admit
`u`.  If not (R3), compare `u` with the elements of the set `Q`, and store `Q` as a witness if
none is removed.  `none` when there is no such `u`, in particular when `A = V`. -/
noncomputable def plan (st : RState n) : Option (Act n) :=
  if h : ∃ u, u ∉ st.A ∧ ¬ st.active u then
    if st.chain (leastOf _ h) then
      some ⟨leastOf _ h, st.lastL (leastOf _ h), st.admit G p (leastOf _ h)⟩
    else
      some ⟨leastOf _ h, wl (st.pick k1 k2 (leastOf _ h)),
        st.store (leastOf _ h) (st.pick k1 k2 (leastOf _ h))⟩
  else none

/-- One iteration of Algorithm R as a step of a deterministic machine. -/
noncomputable def rstep : Step (Fin n) (RState n) := fun st =>
  (plan G p k1 k2 st).map fun act => (act.qs.map fun z => (act.u, z), act.next st)

/-- The initial state: `A = ∅`, no recorded edges, `T_u = N_u`, no witnesses. -/
noncomputable def init : RState n :=
  { A := ∅, R := ∅, T := Nset G p, Q := fun _ => none }

open Classical in
/-- A potential that decreases in every iteration. -/
noncomputable def potential (st : RState n) : ℕ :=
  ∑ u, (st.T u).card + (n + 1) * (Finset.univ \ st.A).card
    + (Finset.univ.filter fun u => u ∉ st.A ∧ ¬ st.active u).card

/-- The number of iterations allowed: the initial potential, `∑_u |N_u| + n² + 2n`. -/
noncomputable def fuel : ℕ := potential (init G p)

open Classical in
/-- The output: an order compatible with the recorded edges. -/
noncomputable def output (st : RState n) : Equiv.Perm (Fin n) :=
  if h : ∃ π' : Equiv.Perm (Fin n), ∀ e ∈ st.R, π' e.1 < π' e.2 then h.choose else 1

end Plan

end Repair

open Repair in
/-- **Algorithm R.**  Draw, for every vertex `u`, a uniformly random order of the vertices and a
uniformly random order of the pairs of vertices (they order `N_u` and the pairs of `N_u`), run
the iterations R1–R3, and output an order compatible with the recorded edges. -/
noncomputable def repair {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) :
    Alg (Fin n) (Equiv.Perm (Fin n)) :=
  Alg.sample (NDist.pi fun _ : Fin n => ordDist (Fin n)) >>= fun σ =>
  Alg.sample (NDist.pi fun _ : Fin n => ordDist (Fin n × Fin n)) >>= fun τ =>
  output <$> runAlg (rstep G p (fun u x => (σ u x : ℕ)) (fun u q => (τ u q : ℕ)))
    (fuel G p) (init G p)

end GenSort
