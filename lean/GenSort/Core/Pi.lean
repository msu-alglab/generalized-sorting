import GenSort.Core.Sample

/-!
# Running a finite family of algorithms one after another

`Alg.piFin K t` runs `t 0, t 1, …, t (K-1)` in turn and collects the outputs.
-/

namespace GenSort

namespace Alg

variable {V : Type} {β : Type}

/-- Run `t 0, …, t (K-1)` in turn and collect their outputs. -/
def piFin : (K : ℕ) → (Fin K → Alg V β) → Alg V (Fin K → β)
  | 0, _ => ret fun i => i.elim0
  | K + 1, t => t 0 >>= fun b => piFin K (fun i => t i.succ) >>= fun f => ret (Fin.cons b f)

variable (o : V → V → Bool)

theorem cost_piFin : ∀ (K : ℕ) (t : Fin K → Alg V β),
    (piFin K t).cost o = ∑ i, (t i).cost o
  | 0, _ => by simp [piFin]
  | K + 1, t => by
    simp only [piFin, cost_bind, cost_ret, E_const, add_zero]
    rw [Fin.sum_univ_succ]
    congr 1
    have := cost_piFin K (fun i => t i.succ)
    simp only [this]

/-- A function of one output has the expectation it has under that algorithm alone. -/
theorem E_piFin_eval : ∀ (K : ℕ) (t : Fin K → Alg V β) (i : Fin K) (g : β → ℝ),
    (piFin K t).E o (fun f => g (f i)) = (t i).E o g
  | 0, _, i, _ => i.elim0
  | K + 1, t, i, g => by
    simp only [piFin, E_bind, E_ret]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [Fin.cons_zero, E_const]
    · simp only [Fin.cons_succ]
      have := E_piFin_eval K (fun i => t i.succ) i' g
      simp only [this, E_const]

theorem E_piFin_sum (K : ℕ) (t : Fin K → Alg V β) (g : Fin K → β → ℝ) :
    (piFin K t).E o (fun f => ∑ i, g i (f i)) = ∑ i, (t i).E o (g i) := by
  rw [E_sum]
  exact Finset.sum_congr rfl fun i _ => E_piFin_eval o K t i (g i)

theorem outs_piFin : ∀ (K : ℕ) (t : Fin K → Alg V β) (f : Fin K → β),
    f ∈ (piFin K t).outs o → ∀ i, f i ∈ (t i).outs o
  | 0, _, _, _, i => i.elim0
  | K + 1, t, f, hf, i => by
    simp only [piFin, mem_outs_bind, outs_ret, Set.mem_singleton_iff] at hf
    obtain ⟨b, hb, f', hf', rfl⟩ := hf
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa using hb
    · simpa using outs_piFin K (fun i => t i.succ) f' hf' i'

theorem legal_piFin {adj : V → V → Prop} : ∀ (K : ℕ) (t : Fin K → Alg V β),
    (∀ i, (t i).Legal adj) → (piFin K t).Legal adj
  | 0, _, _ => trivial
  | K + 1, t, h =>
    legal_bind (h 0) fun _ =>
      legal_bind (legal_piFin K (fun i => t i.succ) fun i => h i.succ) fun _ => trivial

end Alg

end GenSort
