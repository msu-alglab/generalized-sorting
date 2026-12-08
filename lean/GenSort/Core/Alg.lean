import Mathlib

/-!
# Randomized comparison algorithms

The computational model of the paper (Section 1.1): the graph is known, the order is hidden, and
the only access to the order is a *comparison* `x ≺ y?`.  A randomized algorithm is a decision
tree with three kinds of nodes: return a value, compare two vertices and branch on the answer,
or draw a uniform random number below `k + 1` and branch on it.

* `Alg V α` — the trees, a monad.
* `Alg.E o t g` — the expectation of `g (output)` when the comparisons are answered by `o`.
* `Alg.cost o t` — the expected number of comparisons.  **Every** comparison node on the path is
  counted; there is no free caching, so upper bounds proved here are at least as strong as in
  the paper, where repeated comparisons are free.
* `Alg.outs o t` — the set of outputs that can occur, over all random draws.
* `Alg.Legal adj t` — every comparison node of the tree, on every branch, is between adjacent
  vertices.
-/

namespace GenSort

/-- A randomized comparison algorithm over the vertex type `V` with outputs in `α`. -/
inductive Alg (V : Type) (α : Type) : Type
  /-- Stop and output `a`. -/
  | ret (a : α) : Alg V α
  /-- Compare `x` with `y`; continue with `k true` if `x ≺ y` and with `k false` otherwise. -/
  | query (x y : V) (k : Bool → Alg V α) : Alg V α
  /-- Draw `i` uniformly from `Fin (n + 1)` and continue with `k i`. -/
  | rand (n : ℕ) (k : Fin (n + 1) → Alg V α) : Alg V α

namespace Alg

variable {V : Type} {α β γ : Type}

/-- Sequential composition. -/
def bind : Alg V α → (α → Alg V β) → Alg V β
  | ret a, f => f a
  | query x y k, f => query x y (fun b => (k b).bind f)
  | rand n k, f => rand n (fun i => (k i).bind f)

instance : Monad (Alg V) where
  pure := ret
  bind := bind

@[simp] theorem pure_eq_ret (a : α) : (pure a : Alg V α) = ret a := rfl

@[simp] theorem ret_bind (a : α) (f : α → Alg V β) : (ret a : Alg V α) >>= f = f a := rfl

@[simp] theorem query_bind (x y : V) (k : Bool → Alg V α) (f : α → Alg V β) :
    query x y k >>= f = query x y (fun b => k b >>= f) := rfl

@[simp] theorem rand_bind (n : ℕ) (k : Fin (n + 1) → Alg V α) (f : α → Alg V β) :
    rand n k >>= f = rand n (fun i => k i >>= f) := rfl

theorem bind_ret (t : Alg V α) : t >>= ret = t := by
  induction t with
  | ret a => rfl
  | query x y k ih => simp only [query_bind]; congr 1; funext b; exact ih b
  | rand n k ih => simp only [rand_bind]; congr 1; funext i; exact ih i

theorem bind_assoc' (t : Alg V α) (f : α → Alg V β) (g : β → Alg V γ) :
    t >>= f >>= g = t >>= fun a => f a >>= g := by
  induction t with
  | ret a => rfl
  | query x y k ih => simp only [query_bind]; congr 1; funext b; exact ih b
  | rand n k ih => simp only [rand_bind]; congr 1; funext i; exact ih i

instance : LawfulMonad (Alg V) := LawfulMonad.mk'
  (id_map := fun t => bind_ret t)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun t f g => bind_assoc' t f g)

/-! ### Semantics -/

/-- Expectation of `g` applied to the output, when comparisons are answered by `o`. -/
noncomputable def E (o : V → V → Bool) : Alg V α → (α → ℝ) → ℝ
  | ret a, g => g a
  | query x y k, g => (k (o x y)).E o g
  | rand n k, g => (∑ i, (k i).E o g) / (n + 1)

/-- Expected number of comparisons, when comparisons are answered by `o`. -/
noncomputable def cost (o : V → V → Bool) : Alg V α → ℝ
  | ret _ => 0
  | query x y k => 1 + (k (o x y)).cost o
  | rand n k => (∑ i, (k i).cost o) / (n + 1)

/-- The outputs that can occur, over all random draws, when comparisons are answered by `o`. -/
def outs (o : V → V → Bool) : Alg V α → Set α
  | ret a => {a}
  | query x y k => (k (o x y)).outs o
  | rand _ k => ⋃ i, (k i).outs o

/-- Every comparison node of the tree compares two vertices related by `adj`. -/
def Legal (adj : V → V → Prop) : Alg V α → Prop
  | ret _ => True
  | query x y k => adj x y ∧ ∀ b, (k b).Legal adj
  | rand _ k => ∀ i, (k i).Legal adj

/-- The largest number of comparisons on a run, over all random draws. -/
def maxCost (o : V → V → Bool) : Alg V α → ℕ
  | ret _ => 0
  | query x y k => 1 + (k (o x y)).maxCost o
  | rand _ k => Finset.univ.sup fun i => (k i).maxCost o

/-- The largest number of random draws on a run, over all random draws. -/
def maxDraws (o : V → V → Bool) : Alg V α → ℕ
  | ret _ => 0
  | query x y k => (k (o x y)).maxDraws o
  | rand _ k => 1 + Finset.univ.sup fun i => (k i).maxDraws o

/-- Every random node of the tree is a fair coin flip (a uniform draw from `Fin 2`): the
algorithm reads fair random bits one at a time. -/
def FairBits : Alg V α → Prop
  | ret _ => True
  | query _ _ k => ∀ b, (k b).FairBits
  | rand n k => n = 1 ∧ ∀ i, (k i).FairBits

/-- The largest number of random draws on a branch of the tree, over all answers and draws. -/
def depthRand : Alg V α → ℕ
  | ret _ => 0
  | query _ _ k => max (k true).depthRand (k false).depthRand
  | rand _ k => 1 + Finset.univ.sup fun i => (k i).depthRand

section Basic

variable (o : V → V → Bool)

@[simp] theorem E_ret (a : α) (g : α → ℝ) : (ret a : Alg V α).E o g = g a := rfl
@[simp] theorem E_pure (a : α) (g : α → ℝ) : (pure a : Alg V α).E o g = g a := rfl
@[simp] theorem E_query (x y : V) (k : Bool → Alg V α) (g : α → ℝ) :
    (query x y k).E o g = (k (o x y)).E o g := rfl
@[simp] theorem E_rand (n : ℕ) (k : Fin (n + 1) → Alg V α) (g : α → ℝ) :
    (rand n k).E o g = (∑ i, (k i).E o g) / (n + 1) := rfl

@[simp] theorem cost_ret (a : α) : (ret a : Alg V α).cost o = 0 := rfl
@[simp] theorem cost_pure (a : α) : (pure a : Alg V α).cost o = 0 := rfl
@[simp] theorem cost_query (x y : V) (k : Bool → Alg V α) :
    (query x y k).cost o = 1 + (k (o x y)).cost o := rfl
@[simp] theorem cost_rand (n : ℕ) (k : Fin (n + 1) → Alg V α) :
    (rand n k).cost o = (∑ i, (k i).cost o) / (n + 1) := rfl

@[simp] theorem outs_ret (a : α) : (ret a : Alg V α).outs o = {a} := rfl
@[simp] theorem outs_pure (a : α) : (pure a : Alg V α).outs o = {a} := rfl
@[simp] theorem outs_query (x y : V) (k : Bool → Alg V α) :
    (query x y k).outs o = (k (o x y)).outs o := rfl
@[simp] theorem outs_rand (n : ℕ) (k : Fin (n + 1) → Alg V α) :
    (rand n k).outs o = ⋃ i, (k i).outs o := rfl

@[simp] theorem legal_ret (adj : V → V → Prop) (a : α) : (ret a : Alg V α).Legal adj := trivial
@[simp] theorem legal_pure (adj : V → V → Prop) (a : α) : (pure a : Alg V α).Legal adj := trivial
@[simp] theorem legal_query (adj : V → V → Prop) (x y : V) (k : Bool → Alg V α) :
    (query x y k).Legal adj ↔ adj x y ∧ ∀ b, (k b).Legal adj := Iff.rfl
@[simp] theorem legal_rand (adj : V → V → Prop) (n : ℕ) (k : Fin (n + 1) → Alg V α) :
    (rand n k).Legal adj ↔ ∀ i, (k i).Legal adj := Iff.rfl

theorem outs_nonempty (t : Alg V α) : (t.outs o).Nonempty := by
  induction t with
  | ret a => exact ⟨a, rfl⟩
  | query x y k ih => exact ih _
  | rand n k ih =>
    obtain ⟨a, ha⟩ := ih 0
    exact ⟨a, Set.mem_iUnion.2 ⟨0, ha⟩⟩

/-- The expectation only sees the values of `g` on possible outputs. -/
theorem E_congr (t : Alg V α) {g g' : α → ℝ} (h : ∀ a ∈ t.outs o, g a = g' a) :
    t.E o g = t.E o g' := by
  induction t with
  | ret a => exact h a rfl
  | query x y k ih => exact ih _ h
  | rand n k ih =>
    simp only [E_rand]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ih i fun a ha => h a (Set.mem_iUnion.2 ⟨i, ha⟩)

/-- Monotonicity of the expectation, on possible outputs. -/
theorem E_mono (t : Alg V α) {g g' : α → ℝ} (h : ∀ a ∈ t.outs o, g a ≤ g' a) :
    t.E o g ≤ t.E o g' := by
  induction t with
  | ret a => exact h a rfl
  | query x y k ih => exact ih _ h
  | rand n k ih =>
    simp only [E_rand]
    have hn : (0 : ℝ) < n + 1 := by positivity
    apply div_le_div_of_nonneg_right _ hn.le
    exact Finset.sum_le_sum fun i _ => ih i fun a ha => h a (Set.mem_iUnion.2 ⟨i, ha⟩)

@[simp] theorem E_const (t : Alg V α) (c : ℝ) : t.E o (fun _ => c) = c := by
  induction t with
  | ret a => rfl
  | query x y k ih => exact ih _
  | rand n k ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [E_rand, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

theorem E_add (t : Alg V α) (g g' : α → ℝ) :
    t.E o (fun a => g a + g' a) = t.E o g + t.E o g' := by
  induction t with
  | ret a => rfl
  | query x y k ih => exact ih _
  | rand n k ih => simp only [E_rand, ih, Finset.sum_add_distrib, add_div]

theorem E_const_mul (t : Alg V α) (c : ℝ) (g : α → ℝ) :
    t.E o (fun a => c * g a) = c * t.E o g := by
  induction t with
  | ret a => rfl
  | query x y k ih => exact ih _
  | rand n k ih => simp only [E_rand, ih, ← Finset.mul_sum, mul_div_assoc]

theorem E_mul_const (t : Alg V α) (c : ℝ) (g : α → ℝ) :
    t.E o (fun a => g a * c) = t.E o g * c := by
  simp only [mul_comm _ c, E_const_mul]

theorem E_sub (t : Alg V α) (g g' : α → ℝ) :
    t.E o (fun a => g a - g' a) = t.E o g - t.E o g' := by
  have h := E_add o t g (fun a => (-1) * g' a)
  rw [E_const_mul] at h
  simpa [sub_eq_add_neg] using h

theorem E_sum {ι : Type} (s : Finset ι) (t : Alg V α) (g : ι → α → ℝ) :
    t.E o (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, t.E o (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, E_add, ih]

theorem E_nonneg (t : Alg V α) {g : α → ℝ} (h : ∀ a ∈ t.outs o, 0 ≤ g a) : 0 ≤ t.E o g := by
  have := E_mono o t (g := fun _ => 0) (g' := g) h
  simpa using this

theorem E_le_of_forall_le (t : Alg V α) {g : α → ℝ} {c : ℝ} (h : ∀ a ∈ t.outs o, g a ≤ c) :
    t.E o g ≤ c := by
  have := E_mono o t (g := g) (g' := fun _ => c) h
  simpa using this

theorem le_E_of_forall_le (t : Alg V α) {g : α → ℝ} {c : ℝ} (h : ∀ a ∈ t.outs o, c ≤ g a) :
    c ≤ t.E o g := by
  have := E_mono o t (g := fun _ => c) (g' := g) h
  simpa using this

theorem cost_nonneg (t : Alg V α) : 0 ≤ t.cost o := by
  induction t with
  | ret a => exact le_rfl
  | query x y k ih => simp only [cost_query]; linarith [ih (o x y)]
  | rand n k ih =>
    simp only [cost_rand]
    exact div_nonneg (Finset.sum_nonneg fun i _ => ih i) (by positivity)

theorem cost_le_maxCost (t : Alg V α) : t.cost o ≤ t.maxCost o := by
  induction t with
  | ret a => simp [maxCost]
  | query x y k ih => simp only [cost_query, maxCost]; push_cast; linarith [ih (o x y)]
  | rand n k ih =>
    simp only [cost_rand, maxCost]
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn]
    calc ∑ i, (k i).cost o
        ≤ ∑ _i : Fin (n + 1), ((Finset.univ.sup fun i => (k i).maxCost o : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => (ih i).trans ?_
          exact_mod_cast Finset.le_sup (f := fun i => (k i).maxCost o) (Finset.mem_univ i)
      _ = _ := by simp [mul_comm]

/-! ### Composition -/

theorem E_bind (t : Alg V α) (f : α → Alg V β) (g : β → ℝ) :
    (t >>= f).E o g = t.E o (fun a => (f a).E o g) := by
  induction t with
  | ret a => rfl
  | query x y k ih => exact ih _
  | rand n k ih => simp only [rand_bind, E_rand, ih]

theorem cost_bind (t : Alg V α) (f : α → Alg V β) :
    (t >>= f).cost o = t.cost o + t.E o (fun a => (f a).cost o) := by
  induction t with
  | ret a => simp
  | query x y k ih => simp only [query_bind, cost_query, E_query, ih]; ring
  | rand n k ih => simp only [rand_bind, cost_rand, E_rand, ih, Finset.sum_add_distrib, add_div]

theorem outs_bind (t : Alg V α) (f : α → Alg V β) :
    (t >>= f).outs o = ⋃ a ∈ t.outs o, (f a).outs o := by
  induction t with
  | ret a => simp
  | query x y k ih => exact ih _
  | rand n k ih =>
    simp only [rand_bind, outs_rand, ih]
    ext b
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, a, ha, hb⟩; exact ⟨a, ⟨i, ha⟩, hb⟩
    · rintro ⟨a, ⟨i, ha⟩, hb⟩; exact ⟨i, a, ha, hb⟩

theorem mem_outs_bind {t : Alg V α} {f : α → Alg V β} {b : β} :
    b ∈ (t >>= f).outs o ↔ ∃ a ∈ t.outs o, b ∈ (f a).outs o := by
  simp [outs_bind]

theorem legal_bind {adj : V → V → Prop} {t : Alg V α} {f : α → Alg V β}
    (ht : t.Legal adj) (hf : ∀ a, (f a).Legal adj) : (t >>= f).Legal adj := by
  induction t with
  | ret a => exact hf a
  | query x y k ih => exact ⟨ht.1, fun b => ih b (ht.2 b)⟩
  | rand n k ih => exact fun i => ih i (ht i)

theorem legal_of_legal_bind {adj : V → V → Prop} {t : Alg V α} {f : α → Alg V β}
    (h : (t >>= f).Legal adj) : t.Legal adj := by
  induction t with
  | ret a => trivial
  | query x y k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | rand n k ih => exact fun i => ih i (h i)

theorem maxCost_bind_le (t : Alg V α) (f : α → Alg V β) (c : ℕ)
    (hf : ∀ a ∈ t.outs o, (f a).maxCost o ≤ c) : (t >>= f).maxCost o ≤ t.maxCost o + c := by
  induction t with
  | ret a => simpa [maxCost] using hf a rfl
  | query x y k ih =>
    simp only [query_bind, maxCost]
    have := ih (o x y) hf
    omega
  | rand n k ih =>
    simp only [rand_bind, maxCost]
    refine Finset.sup_le fun i _ => ?_
    have h1 := ih i fun a ha => hf a (Set.mem_iUnion.2 ⟨i, ha⟩)
    have h2 : (k i).maxCost o ≤ Finset.univ.sup fun i => (k i).maxCost o :=
      Finset.le_sup (f := fun i => (k i).maxCost o) (Finset.mem_univ i)
    omega

@[simp] theorem E_map (t : Alg V α) (f : α → β) (g : β → ℝ) :
    (f <$> t).E o g = t.E o (fun a => g (f a)) := by
  rw [map_eq_pure_bind, E_bind]; rfl

@[simp] theorem cost_map (t : Alg V α) (f : α → β) : (f <$> t).cost o = t.cost o := by
  rw [map_eq_pure_bind, cost_bind]; simp

theorem outs_map (t : Alg V α) (f : α → β) : (f <$> t).outs o = f '' t.outs o := by
  rw [map_eq_pure_bind, outs_bind]; ext b; simp [eq_comm]

theorem legal_map {adj : V → V → Prop} {t : Alg V α} (f : α → β) (ht : t.Legal adj) :
    (f <$> t).Legal adj := by
  rw [map_eq_pure_bind]; exact legal_bind ht fun _ => trivial

end Basic

end Alg

end GenSort
