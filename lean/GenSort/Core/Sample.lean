import GenSort.Core.Alg
import GenSort.Core.Dist

/-!
# Sampling and batched comparisons

* `Alg.sample d` draws from a distribution with natural-number weights, using one uniform draw.
* `Alg.askList l` compares all pairs of a list and returns the answers as a function
  (`false` outside the list); `Alg.askSet s` does the same for a finite set.
-/

noncomputable section

namespace GenSort

namespace NDist

variable {β : Type} [Fintype β]

/-- Numbering of the unit weights: the weight of `b` is the number of indices mapped to `b`. -/
def unitsEquiv (d : NDist β) : (Σ b, Fin (d.w b)) ≃ Fin d.total :=
  Fintype.equivFinOfCardEq (by simp [NDist.total])

/-- The point that owns the `i`-th unit of weight. -/
def locate (d : NDist β) (i : Fin d.total) : β := (d.unitsEquiv.symm i).1

theorem sum_locate (d : NDist β) (g : β → ℝ) :
    ∑ i : Fin d.total, g (d.locate i) = ∑ b, (d.w b : ℝ) * g b := by
  rw [← Fintype.sum_equiv d.unitsEquiv (fun p => g p.1) (fun i => g (d.locate i))
    (fun p => by simp [locate])]
  rw [Fintype.sum_sigma]
  simp

theorem locate_w_pos (d : NDist β) (i : Fin d.total) : 0 < d.w (d.locate i) := by
  have := (d.unitsEquiv.symm i).2.pos
  exact this

theorem exists_locate (d : NDist β) {b : β} (hb : 0 < d.w b) : ∃ i, d.locate i = b :=
  ⟨d.unitsEquiv ⟨b, ⟨0, hb⟩⟩, by simp [locate]⟩

end NDist

namespace Alg

variable {V : Type} {α β : Type}

/-- Draw from a distribution with natural-number weights, with one uniform draw. -/
def sample [Fintype β] (d : NDist β) : Alg V β :=
  rand (d.total - 1) fun i => ret (d.locate (Fin.cast (Nat.sub_add_cancel d.total_pos) i))

section Sample

variable [Fintype β] (o : V → V → Bool) (d : NDist β)

theorem E_sample (g : β → ℝ) : (sample d : Alg V β).E o g = d.toDist.E g := by
  have ht : ((d.total - 1 : ℕ) : ℝ) + 1 = d.total := by
    have := d.total_pos
    rw [Nat.cast_sub (by omega)]; simp
  simp only [sample, E_rand, E_ret, ht]
  have h1 : ∑ i : Fin (d.total - 1 + 1), g (d.locate (Fin.cast (Nat.sub_add_cancel d.total_pos) i))
      = ∑ i : Fin d.total, g (d.locate i) :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel d.total_pos)) _ _ fun i => rfl
  rw [h1, NDist.sum_locate, Dist.E, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [NDist.toDist_w]; ring

@[simp] theorem cost_sample : (sample d : Alg V β).cost o = 0 := by
  simp [sample]

theorem outs_sample : (sample d : Alg V β).outs o = {b | 0 < d.w b} := by
  ext b
  simp only [sample, outs_rand, outs_ret, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩; exact d.locate_w_pos _
  · intro hb
    obtain ⟨i, hi⟩ := d.exists_locate hb
    exact ⟨Fin.cast (Nat.sub_add_cancel d.total_pos).symm i, by simp [hi]⟩

@[simp] theorem legal_sample (adj : V → V → Prop) : (sample d : Alg V β).Legal adj := by
  simp [sample]

theorem E_sample_bind (f : β → Alg V α) (g : α → ℝ) :
    (sample d >>= f).E o g = d.toDist.E fun b => (f b).E o g := by
  rw [E_bind, E_sample]

theorem cost_sample_bind (f : β → Alg V α) :
    (sample d >>= f).cost o = d.toDist.E fun b => (f b).cost o := by
  rw [cost_bind, E_sample, cost_sample, zero_add]

theorem legal_sample_bind {adj : V → V → Prop} {f : β → Alg V α} (hf : ∀ b, (f b).Legal adj) :
    (sample d >>= f).Legal adj :=
  legal_bind (legal_sample d adj) hf

end Sample

/-! ### Comparisons -/

/-- One comparison. -/
def ask (x y : V) : Alg V Bool := query x y ret

variable [DecidableEq V]

/-- The answers of `o` on the pairs of `l`, and `false` elsewhere. -/
def know (l : List (V × V)) (o : V → V → Bool) : V → V → Bool :=
  fun x y => decide ((x, y) ∈ l) && o x y

/-- Compare all pairs of a list, in order; return the answers as a function. -/
def askList : List (V × V) → Alg V (V → V → Bool)
  | [] => ret fun _ _ => false
  | p :: l => query p.1 p.2 fun b =>
      askList l >>= fun f => ret fun x y => if (x, y) = p then b else f x y

section Ask

variable (o : V → V → Bool)

theorem E_askList_bind (l : List (V × V)) (k : (V → V → Bool) → Alg V α) (g : α → ℝ) :
    (askList l >>= k).E o g = (k (know l o)).E o g := by
  induction l generalizing k with
  | nil =>
    have : know ([] : List (V × V)) o = fun _ _ => false := by funext x y; simp [know]
    simp [askList, this]
  | cons p l ih =>
    simp only [askList, query_bind, E_query, bind_assoc, ret_bind]
    rw [ih]
    congr 2
    funext x y
    by_cases h : (x, y) = p
    · subst h; simp [know]
    · simp [know, h]

theorem cost_askList_bind (l : List (V × V)) (k : (V → V → Bool) → Alg V α) :
    (askList l >>= k).cost o = l.length + (k (know l o)).cost o := by
  induction l generalizing k with
  | nil =>
    have : know ([] : List (V × V)) o = fun _ _ => false := by funext x y; simp [know]
    simp [askList, this]
  | cons p l ih =>
    simp only [askList, query_bind, cost_query, bind_assoc, ret_bind]
    rw [ih]
    have : (fun x y => if (x, y) = p then o p.1 p.2 else know l o x y) = know (p :: l) o := by
      funext x y
      by_cases h : (x, y) = p
      · subst h; simp [know]
      · simp [know, h]
    rw [this]
    push_cast [List.length_cons]
    ring

theorem outs_askList (l : List (V × V)) : (askList l).outs o = {know l o} := by
  induction l with
  | nil =>
    have : know ([] : List (V × V)) o = fun _ _ => false := by funext x y; simp [know]
    simp [askList, this]
  | cons p l ih =>
    simp only [askList, outs_query, outs_bind, ih, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      outs_ret]
    congr 1
    funext x y
    by_cases h : (x, y) = p
    · subst h; simp [know]
    · simp [know, h]

theorem legal_askList {adj : V → V → Prop} (l : List (V × V)) :
    (askList l).Legal adj ↔ ∀ p ∈ l, adj p.1 p.2 := by
  induction l with
  | nil => simp [askList]
  | cons p l ih =>
    simp only [askList, legal_query, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ih.1 (legal_of_legal_bind (h2 true))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun b => legal_bind (ih.2 h2) fun _ => trivial⟩

/-- Compare all pairs of a finite set; return the answers as a function. -/
def askSet (s : Finset (V × V)) : Alg V (V → V → Bool) := askList s.toList

/-- The answers of `o` on the pairs of `s`, and `false` elsewhere. -/
def knowS (s : Finset (V × V)) (o : V → V → Bool) : V → V → Bool :=
  fun x y => decide ((x, y) ∈ s) && o x y

theorem know_toList (s : Finset (V × V)) : know s.toList o = knowS s o := by
  funext x y; simp [know, knowS]

theorem E_askSet_bind (s : Finset (V × V)) (k : (V → V → Bool) → Alg V α) (g : α → ℝ) :
    (askSet s >>= k).E o g = (k (knowS s o)).E o g := by
  rw [askSet, E_askList_bind, know_toList]

theorem cost_askSet_bind (s : Finset (V × V)) (k : (V → V → Bool) → Alg V α) :
    (askSet s >>= k).cost o = s.card + (k (knowS s o)).cost o := by
  rw [askSet, cost_askList_bind, know_toList, Finset.length_toList]

theorem outs_askSet (s : Finset (V × V)) : (askSet s).outs o = {knowS s o} := by
  rw [askSet, outs_askList, know_toList]

theorem legal_askSet {adj : V → V → Prop} (s : Finset (V × V)) :
    (askSet s).Legal adj ↔ ∀ p ∈ s, adj p.1 p.2 := by
  simp [askSet, legal_askList]

end Ask

end Alg

end GenSort
