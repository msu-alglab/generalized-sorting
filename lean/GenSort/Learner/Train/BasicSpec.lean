import GenSort.Learner.Train.Basic
import GenSort.Learner.Train.BasicCost
import GenSort.Learner.Train.BasicIncomplete

/-!
# Training of one class: the output conditions and the pilot bounds of `TrainSpec`

Proved here:

* `train_outs_spec` — field `outs`
* `train_pilots_card` — field `pilots_card`
* `train_pilots_in_stars` — field `pilots_in_stars`
* `train_flagged_cells` — field `flagged_cells`

Importing this file also gives the three other fields proved for `train` in this directory:
`train_legal` (field `legal`, in `Defs.lean`), `train_cost` (field `cost`, in `BasicCost.lean`)
and `train_incomplete` (field `incomplete`, in `BasicIncomplete.lean`).
-/

namespace GenSort

variable {n : ℕ}

/-- The conditions of the field `outs` for the pure function. -/
theorem trainFn_spec (T : Table n) (m : ℕ) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool)
    (refs : Copy n → Fin b0 → Fin T.D) (batch : Fin m → Cell n) :
    (trainFn T m o pilots refs batch).ret.length ≤ qOf n T.D ∧
    (trainFn T m o pilots refs batch).ret.Nodup ∧
    (∀ v ∈ (trainFn T m o pilots refs batch).ret, v ∈ T.F.image T.star) ∧
    (trainFn T m o pilots refs batch).rankFlip ⊆ T.F ∧
    ((trainFn T m o pilots refs batch).complete = false →
      (trainFn T m o pilots refs batch).ret = [] ∧
      (trainFn T m o pilots refs batch).rankFlip = ∅) := by
  unfold trainFn
  cases trainRecs T o batch with
  | none => simp [incompleteOut]
  | some e =>
    obtain ⟨h1, h2, h3, h4⟩ := trainOut_spec T o pilots refs e
    exact ⟨h1, h2, h3, h4, fun h => absurd h (by simp [trainOut])⟩

/-- **Field `outs` of `TrainSpec`.** -/
theorem train_outs_spec : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    ∀ out ∈ (train T m).outs (ord π),
    out.ret.length ≤ qOf n T.D ∧ out.ret.Nodup ∧ (∀ v ∈ out.ret, v ∈ T.F.image T.star) ∧
    out.rankFlip ⊆ T.F ∧ (out.complete = false → out.ret = [] ∧ out.rankFlip = ∅) := by
  intro T m π out hout
  by_cases hF : T.F.Nonempty
  · obtain ⟨pilots, refs, batch, _, rfl⟩ := train_outs T m (ord π) hF hout
    exact trainFn_spec T m (ord π) pilots refs batch
  · rw [train_of_empty T m hF, Alg.outs_pure, Set.mem_singleton_iff] at hout
    subst hout
    simp [incompleteOut]

/-- **Field `pilots_card` of `TrainSpec`.** -/
theorem train_pilots_card : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    (train T m).E (ord π) (fun out =>
        (((T.F.image T.head).filter fun x => out.pilots x = true).card : ℝ))
      ≤ 2 * n * h0 / T.D := by
  intro T m π
  have hD : (0 : ℝ) < T.D := by exact_mod_cast T.D_pos
  by_cases hF : T.F.Nonempty
  · rw [train_E T m (ord π) hF]
    simp only [trainFn_pilots, Dist.E_const]
    have h := pilotsDist_E_card T (T.F.image T.head) (fun x => x)
    beta_reduce at h
    rw [h]
    have h1 : ((T.F.image T.head).card : ℝ) ≤ 2 * n := by exact_mod_cast T.heads_card
    calc ((T.F.image T.head).card : ℝ) * pilotP T ≤ 2 * n * (h0 / T.D) :=
          mul_le_mul h1 (pilotP_le T) (pilotP_nonneg T) (by positivity)
      _ = 2 * n * h0 / T.D := by ring
  · rw [train_of_empty T m hF, Alg.E_pure]
    have h0' : ((T.F.image T.head).filter fun x => (incompleteOut (n := n) fun _ => false).pilots x
        = true) = ∅ := by
      simp [incompleteOut]
    rw [h0', Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Field `pilots_in_stars` of `TrainSpec`.** -/
theorem train_pilots_in_stars : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    (train T m).E (ord π) (fun out =>
        ∑ c ∈ T.F, (((T.N (T.star c)).filter fun x => out.pilots x = true).card : ℝ))
      ≤ T.F.card * h0 := by
  intro T m π
  by_cases hF : T.F.Nonempty
  · rw [train_E T m (ord π) hF]
    simp only [trainFn_pilots, Dist.E_const]
    rw [Dist.E_sum]
    calc ∑ c ∈ T.F, (pilotsDist T).E
            (fun p => (((T.N (T.star c)).filter fun x => p x = true).card : ℝ))
        ≤ ∑ _c ∈ T.F, (h0 : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h := pilotsDist_E_card T (T.N (T.star c)) (fun x => x)
          beta_reduce at h
          rw [h]
          have h1 : ((T.N (T.star c)).card : ℝ) ≤ T.D := by exact_mod_cast T.card_N_le _
          exact (mul_le_mul_of_nonneg_right h1 (pilotP_nonneg T)).trans
            (by rw [mul_comm]; exact pilotP_mul_D_le T)
      _ = T.F.card * h0 := by rw [Finset.sum_const, nsmul_eq_mul]
  · have hE : T.F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    rw [train_of_empty T m hF, Alg.E_pure, hE]
    simp

open Classical in
/-- The cells at flagged stars: at most `D` for every positive cell whose head is a pilot. -/
theorem card_flagged_le (T : Table n) (o : Fin n → Fin n → Bool) (pilots : Copy n → Bool) :
    (T.F.filter fun c => T.flagged o pilots (T.star c)).card
      ≤ ((T.B o).filter fun c => pilots (T.head c) = true).card * T.D := by
  have hsub : (T.F.filter fun c => T.flagged o pilots (T.star c))
      ⊆ ((T.B o).filter fun c => pilots (T.head c) = true).biUnion
          fun c' => T.F.filter fun c => T.star c = T.star c' := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨c', hc', hs, hp, hpos⟩ := hc.2
    rw [Finset.mem_biUnion]
    refine ⟨c', ?_, ?_⟩
    · rw [Finset.mem_filter, Table.B, Finset.mem_filter]
      exact ⟨⟨hc', hpos⟩, hp⟩
    · rw [Finset.mem_filter]
      exact ⟨hc.1, hs.symm⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun c' _ => T.star_card _)

open Classical in
/-- **Field `flagged_cells` of `TrainSpec`.** -/
theorem train_flagged_cells : ∀ (T : Table n) (m : ℕ) (π : Equiv.Perm (Fin n)),
    (train T m).E (ord π) (fun out =>
        ((T.F.filter fun c => T.flagged (ord π) out.pilots (T.star c)).card : ℝ))
      ≤ h0 * (T.B (ord π)).card := by
  intro T m π
  by_cases hF : T.F.Nonempty
  · rw [train_E T m (ord π) hF]
    simp only [trainFn_pilots, Dist.E_const]
    calc (pilotsDist T).E (fun p =>
            ((T.F.filter fun c => T.flagged (ord π) p (T.star c)).card : ℝ))
        ≤ (pilotsDist T).E (fun p =>
            (((T.B (ord π)).filter fun c => p (T.head c) = true).card : ℝ) * T.D) := by
          refine Dist.E_mono' _ fun p => ?_
          exact_mod_cast card_flagged_le T (ord π) p
      _ = (T.B (ord π)).card * pilotP T * T.D := by
          rw [Dist.E_mul_const, pilotsDist_E_card T (T.B (ord π)) T.head]
      _ ≤ h0 * (T.B (ord π)).card := by
          have h := pilotP_mul_D_le T
          have hB : (0 : ℝ) ≤ (T.B (ord π)).card := Nat.cast_nonneg _
          nlinarith
  · have hE : T.F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    rw [train_of_empty T m hF, Alg.E_pure, hE]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity

end GenSort
