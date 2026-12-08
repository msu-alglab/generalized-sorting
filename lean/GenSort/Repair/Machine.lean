import GenSort.Core.Sample

/-!
# Deterministic machines as comparison algorithms

A deterministic state machine whose every step makes a list of comparisons and then moves to a
state that depends on the answers.  `runAlg` runs it for a given number of steps as a comparison
algorithm; `runP` and `costP` are the final state and the number of comparisons of the same run
as pure functions of the oracle.  The simulation lemmas `outs_runAlg`, `cost_runAlg`,
`legal_runAlg` connect the two.  (General lemmas about `Alg`; they could be moved to `Core`.)

Also two small choice operators: the least element of `Fin n` with a property, and a minimizer
of a key over a finite set.
-/

namespace GenSort

namespace Repair

open Alg

section Machine

variable {V σ : Type} [DecidableEq V]

/-- One step of a deterministic machine: `none` halts; `some (l, f)` makes the comparisons of the
list `l` and continues from the state `f a`, where `a` holds the answers. -/
abbrev Step (V σ : Type) := σ → Option (List (V × V) × ((V → V → Bool) → σ))

/-- Run a machine for at most `k` steps, as a comparison algorithm that returns the last state. -/
def runAlg (step : Step V σ) : ℕ → σ → Alg V σ
  | 0, s => ret s
  | k + 1, s =>
    match step s with
    | none => ret s
    | some (l, f) => askList l >>= fun a => runAlg step k (f a)

/-- The last state of the run of at most `k` steps when comparisons are answered by `o`. -/
def runP (step : Step V σ) (o : V → V → Bool) : ℕ → σ → σ
  | 0, s => s
  | k + 1, s =>
    match step s with
    | none => s
    | some (l, f) => runP step o k (f (know l o))

/-- The number of comparisons of the run of at most `k` steps. -/
def costP (step : Step V σ) (o : V → V → Bool) : ℕ → σ → ℕ
  | 0, _ => 0
  | k + 1, s =>
    match step s with
    | none => 0
    | some (l, f) => l.length + costP step o k (f (know l o))

variable (step : Step V σ) (o : V → V → Bool)

theorem runP_succ_none {s : σ} (k : ℕ) (h : step s = none) : runP step o (k + 1) s = s := by
  simp [runP, h]

theorem runP_succ_some {s : σ} (k : ℕ) {l : List (V × V)} {f : (V → V → Bool) → σ}
    (h : step s = some (l, f)) : runP step o (k + 1) s = runP step o k (f (know l o)) := by
  simp [runP, h]

theorem costP_succ_none {s : σ} (k : ℕ) (h : step s = none) : costP step o (k + 1) s = 0 := by
  simp [costP, h]

theorem costP_succ_some {s : σ} (k : ℕ) {l : List (V × V)} {f : (V → V → Bool) → σ}
    (h : step s = some (l, f)) :
    costP step o (k + 1) s = l.length + costP step o k (f (know l o)) := by
  simp [costP, h]

theorem outs_runAlg (k : ℕ) (s : σ) : (runAlg step k s).outs o = {runP step o k s} := by
  induction k generalizing s with
  | zero => simp [runAlg, runP]
  | succ k ih =>
    cases h : step s with
    | none => simp [runAlg, runP, h]
    | some lf =>
      obtain ⟨l, f⟩ := lf
      simp [runAlg, runP, h, outs_bind, outs_askList, ih]

theorem cost_runAlg (k : ℕ) (s : σ) : (runAlg step k s).cost o = costP step o k s := by
  induction k generalizing s with
  | zero => simp [runAlg, costP]
  | succ k ih =>
    cases h : step s with
    | none => simp [runAlg, costP, h]
    | some lf =>
      obtain ⟨l, f⟩ := lf
      simp only [runAlg, costP, h]
      rw [cost_askList_bind, ih]
      push_cast
      rfl

theorem legal_runAlg {adj : V → V → Prop} (Inv : σ → Prop)
    (hstep : ∀ s, Inv s → ∀ l f, step s = some (l, f) →
      (∀ p ∈ l, adj p.1 p.2) ∧ ∀ a, Inv (f a))
    (k : ℕ) (s : σ) (hs : Inv s) : (runAlg step k s).Legal adj := by
  induction k generalizing s with
  | zero => simp [runAlg]
  | succ k ih =>
    cases h : step s with
    | none => simp [runAlg, h]
    | some lf =>
      obtain ⟨l, f⟩ := lf
      simp only [runAlg, h]
      obtain ⟨h1, h2⟩ := hstep s hs l f h
      exact legal_bind ((legal_askList l).2 h1) fun a => ih (f a) (h2 a)

end Machine

/-! ### Choice operators -/

theorem exists_least {n : ℕ} (P : Fin n → Prop) (h : ∃ u, P u) :
    ∃ u, P u ∧ ∀ v, P v → u ≤ v := by
  classical
  obtain ⟨u0, hu0⟩ := h
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter P).exists_min_image id ⟨u0, by simp [hu0]⟩
  exact ⟨u, by simpa using hu, fun v hv => hmin v (by simp [hv])⟩

/-- The least element of `Fin n` with the property `P`. -/
noncomputable def leastOf {n : ℕ} (P : Fin n → Prop) (h : ∃ u, P u) : Fin n :=
  (exists_least P h).choose

theorem leastOf_spec {n : ℕ} (P : Fin n → Prop) (h : ∃ u, P u) : P (leastOf P h) :=
  (exists_least P h).choose_spec.1

theorem leastOf_le {n : ℕ} (P : Fin n → Prop) (h : ∃ u, P u) {v : Fin n} (hv : P v) :
    leastOf P h ≤ v :=
  (exists_least P h).choose_spec.2 v hv

theorem leastOf_eq {n : ℕ} (P : Fin n → Prop) (h : ∃ u, P u) {u : Fin n} (hu : P u)
    (hmin : ∀ v, P v → u ≤ v) : leastOf P h = u :=
  le_antisymm (leastOf_le P h hu) (hmin _ (leastOf_spec P h))

open Classical in
/-- An element of `s` with the least key `f`, or `d` if `s` is empty. -/
noncomputable def argminOn {α : Type} (f : α → ℕ) (s : Finset α) (d : α) : α :=
  if h : s.Nonempty then (s.exists_min_image f h).choose else d

theorem argminOn_mem {α : Type} (f : α → ℕ) {s : Finset α} (d : α) (h : s.Nonempty) :
    argminOn f s d ∈ s := by
  rw [argminOn, dite_eq_left h]
  exact (s.exists_min_image f h).choose_spec.1

theorem argminOn_le {α : Type} (f : α → ℕ) {s : Finset α} (d : α) {x : α} (hx : x ∈ s) :
    f (argminOn f s d) ≤ f x := by
  have h : s.Nonempty := ⟨x, hx⟩
  rw [argminOn, dite_eq_left h]
  exact (s.exists_min_image f h).choose_spec.2 x hx

end Repair

end GenSort
