import GenSort.Learner.Table

/-!
# What the training of one class must satisfy (Section 5, and the flag bounds of Section 7.1)

`TrainSpec train` collects the properties of the training procedure that the assembly of the
learner (Section 7) uses.  `train T m` trains the class with residual table `T` on a batch of
`m` independent uniform cells.  All constants are those of `GenSort/Learner/Consts.lean`:
`k = kOf D`, `q = qOf n D`, `N = NOf n D`, pilot probability `min(1, h₀/D)`, `b₀` references.
-/

namespace GenSort

open Classical in
/-- The requirements on the training of one class. -/
structure TrainSpec {n : ℕ} (train : Table n → ℕ → Alg (Fin n) (TrainOut n)) : Prop where
  /-- Training only compares cells of the table. -/
  legal : ∀ (T : Table n) (m : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ c ∈ T.F, adj c.2 c.1) → (train T m).Legal adj
  /-- The retained stars are at most `q` distinct stars of the table; the rank correction flips
  cells of the table; an incomplete class retains and flips nothing. -/
  outs : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)), ∀ out ∈ (train T m).outs (ord π),
    out.ret.length ≤ qOf n T.D ∧ out.ret.Nodup ∧ (∀ v ∈ out.ret, v ∈ T.F.image T.star) ∧
    out.rankFlip ⊆ T.F ∧ (out.complete = false → out.ret = [] ∧ out.rankFlip = ∅)
  /-- **Lemma 5.2** (with Lemma 5.1): in a complete class, the ideal correction misses at most a
  fraction `ε₁ ≤ 1/12` of the positive cells in expectation. -/
  miss : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    Dstar ≤ T.D → T.D ≤ n → n * T.D ≤ 2 * T.F.card →
    (train T m).E (ord π) (fun out =>
        if out.complete then ((T.B (ord π) \ T.cstar (ord π) out).card : ℝ) else 0)
      ≤ (T.B (ord π)).card / 12
  /-- **Lemma 5.3**, rank correction: at most `4f/(b₀ + 1) = f/36` cells are flipped in
  expectation. -/
  rankFlip_card : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    Dstar ≤ T.D → T.D ≤ n → n * T.D ≤ 2 * T.F.card →
    (train T m).E (ord π) (fun out => (out.rankFlip.card : ℝ)) ≤ T.F.card / 36
  /-- **Lemma 5.3**, marks: the marked left copies have at most `f/36` cells in expectation. -/
  marked_cells : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    Dstar ≤ T.D → T.D ≤ n → n * T.D ≤ 2 * T.F.card →
    (train T m).E (ord π) (fun out =>
        ((T.F.filter fun c => T.marked (ord π) out.ret (T.head c)).card : ℝ))
      ≤ T.F.card / 36
  /-- **Lemma 5.3**, comparisons: batch, flags of the record stars and head tests. -/
  cost : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)), T.F.Nonempty →
    (train T m).cost (ord π)
      ≤ (1 + h0) * m + (m : ℝ) ^ 2 * (T.B (ord π)).card * (T.D : ℝ) ^ 2 / (T.F.card : ℝ) ^ 2
  /-- Section 7.1: the flagged stars have at most `h₀ |B|` cells in expectation. -/
  flagged_cells : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    (train T m).E (ord π) (fun out =>
        ((T.F.filter fun c => T.flagged (ord π) out.pilots (T.star c)).card : ℝ))
      ≤ h0 * (T.B (ord π)).card
  /-- Section 7.2: if the expected number of records is at least `2N + 31`, the class is
  incomplete with probability at most `e^{-31/8} < 1/36` (Fact 2.1). -/
  incomplete : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)), T.F.Nonempty →
    (2 * NOf n T.D + 31 : ℝ) ≤ m * (T.B (ord π)).card / T.F.card →
    (train T m).E (ord π) (fun out => if out.complete then 0 else 1) ≤ 1 / 36
  /-- Section 7.1: the expected number of pilots among the left copies is at most `2n h₀/D`. -/
  pilots_card : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    (train T m).E (ord π) (fun out =>
        (((T.F.image T.head).filter fun x => out.pilots x = true).card : ℝ))
      ≤ 2 * n * h0 / T.D
  /-- Section 7.1: a star has at most `h₀` pilots among its heads in expectation; summed over
  the cells of the table. -/
  pilots_in_stars : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    (train T m).E (ord π) (fun out =>
        ∑ c ∈ T.F, (((T.N (T.star c)).filter fun x => out.pilots x = true).card : ℝ))
      ≤ T.F.card * h0

end GenSort
