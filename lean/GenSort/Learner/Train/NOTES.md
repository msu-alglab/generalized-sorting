# Training of one class: what `Defs.lean` contains

`import GenSort.Learner.Train.Defs`. Everything is in `namespace GenSort`, `n` is implicit,
`T : Table n`, `o : Fin n → Fin n → Bool` is the oracle (nothing in the definitions knows `ord π`).
`N = NOf n T.D`, `k = kOf T.D`. The statements in `Defs.lean` are frozen (marker `DEFS_READY`);
shared lemmas proved later go to `Basic.lean` (general facts on the definitions) and are listed
at the end of this file.

## Draws

| name | type | meaning |
|---|---|---|
| `pilotDist T` | `Dist Bool` | `true` with probability `min h0 D / D` (`= (pilotND T).toDist`, weights `min h0 T.D` and `T.D - min h0 T.D`) |
| `pilotsDist T` | `Dist (Copy n → Bool)` | `Dist.pi fun _ => pilotDist T` |
| `slotDist T` | `Dist (Fin T.D)` | `Dist.uniformOn univ _` |
| `refsDist T` | `Dist (Copy n → Fin b0 → Fin T.D)` | `Dist.pi fun _ => Dist.pi fun _ => slotDist T` |
| `batchDist T hF m` | `Dist (Fin m → Cell n)` | `(Dist.uniformOn T.F hF).iid m`, the form of `first_records_uniform` |
| `drawsDist T m hF` | `Dist (pilots × refs × batch)` | `(pilotsDist T).prod ((refsDist T).prod (batchDist T hF m))` |

`pilotsND`, `slotND`, `refsND`, `batchND` are the `NDist`s that the algorithm samples, with
`pilotsND_toDist`, `refsND_toDist`, `batchND_toDist`.

## The pure function, piece by piece

All pieces after the records take the records as an arbitrary tuple `e : Fin N → Cell n` (any `N`).

- `trainRecs T o batch : Option (Fin (NOf n T.D) → Cell n)`: `some` of the first `N` records if
  there are at least `N`, else `none`. `trainRecs_eq` (for any `[Inhabited (Cell n)]`):
  `= if N ≤ (recs batch (T.B o)).length then some (firstRecs batch (T.B o) N) else none`.
  An instance is `cellInh hn` for `hn : 0 < n`; `Table.n_pos T hF : 0 < n`.
- `Table.flaggedB T o pilots v : Bool` with `flaggedB_iff : … = true ↔ T.flagged o pilots v`.
- `unflagged T o pilots e : Finset (Fin N)`; `mem_unflagged : j ∈ … ↔ ¬ T.flagged o pilots (T.star (e j))`.
- `headArcs T o U e : Finset (Fin N × Fin N)`; `mem_headArcs`: `(j, l) ∈ … ↔ j ∈ U ∧ l ∈ U ∧ j ≠ l ∧
  ∃ c ∈ T.F, T.head c = T.head (e j) ∧ T.star c = T.star (e l) ∧ cellPos o c = false`.
  `arcs T o pilots e := headArcs T o (unflagged T o pilots e) e`.
- `scanLE dp j l := dp l < dp j ∨ (dp j = dp l ∧ j ≤ l)` (decidable, transitive, antisymmetric, total);
  `scanOrder A U : List (Fin N) := U.sort (scanLE (depth A))` (decreasing depth, ties by index).
- `scanList T k e : List (Fin N) → Finset (Copy n) → List (Fin N)`: the scan of a list of records
  from a covered set `Y`; `j :: l` is retained iff `k < (T.N (T.star (e j)) \ Y).card`, and then
  `Y` becomes `Y ∪ T.N (T.star (e j))`. `scanCov T k e l Y` is the covered set after the scan.
- `retIdxOf T e U A := scanList T (kOf T.D) e (scanOrder A U) ∅`,
  `retIdx T o pilots e := retIdxOf T e (unflagged …) (arcs …)` (retained records, scan order),
  `retOf T o pilots e := (retIdx T o pilots e).map fun j => T.star (e j)` (their stars).
- `copyId x : ℕ := x.1 * n + x.2` (`copyId_injective`); `bitVec T ret x : List Bool :=
  ret.map fun v => decide (x ∈ T.N v)`;
  `rankAbove T ret x z : Prop := bitVec T ret x < bitVec T ret z ∨ (bitVec T ret x = bitVec T ret z ∧ copyId x < copyId z)`
  (decidable; for an arbitrary list `ret` of stars).
- `Table.slot T v s : Option (Copy n) := (T.N v).toList[s]?` for `s : Fin T.D` (`none` = blank);
  `aboveSlot T ret x : Option (Copy n) → Prop` (`none ↦ True`, `some z ↦ rankAbove T ret x z`,
  simp lemmas `aboveSlot_none`, `aboveSlot_some`).
- `rankFlipOf T ret refs : Finset (Cell n)`; `mem_rankFlipOf : c ∈ … ↔ c ∈ T.F ∧
  ∀ r : Fin b0, aboveSlot T ret (T.head c) (T.slot (T.star c) (refs (T.star c) r))`.
- `trainOut T o pilots refs e : TrainOut n := ⟨true, retOf T o pilots e, pilots, rankFlipOf T (retOf T o pilots e) refs⟩`,
  `incompleteOut pilots := ⟨false, [], pilots, ∅⟩`.
- `trainFn T m o pilots refs batch : TrainOut n`. Use it through `trainFn_eq` (for any
  `[Inhabited (Cell n)]`): `trainFn T m o pilots refs batch = if N ≤ (recs batch (T.B o)).length
  then trainOut T o pilots refs (firstRecs batch (T.B o) N) else incompleteOut pilots`.

## The algorithm and the simulation lemmas

`train T m : Alg (Fin n) (TrainOut n)`: if `T.F` is empty it returns `incompleteOut fun _ => false`
(`train_of_empty`); otherwise it samples pilots, refs, batch and runs `trainRun`, which compares
`batchCells T batch`, then (complete class) `flagCells T pilots e` and
`headCells T (unflagged …) e`, and computes the output from the answers.

- `train_E T m o hF g : (train T m).E o g = (pilotsDist T).E fun pilots => (refsDist T).E fun refs =>
  (batchDist T hF m).E fun batch => g (trainFn T m o pilots refs batch)`.
- `train_E_prod T m o hF g : (train T m).E o g = (drawsDist T m hF).E fun ω => g (trainFn T m o ω.1 ω.2.1 ω.2.2)`.
- `train_cost_eq T m o hF : (train T m).cost o = (pilotsDist T).E fun pilots =>
  (batchDist T hF m).E fun batch => (trainComps T m o pilots batch : ℝ)`, where `trainComps` is
  `|batchCells| + (|flagCells| + |headCells| if complete)`, unfolded by `trainComps_eq`.
- `train_outs T m o hF : out ∈ (train T m).outs o → ∃ pilots refs batch, (∀ i, batch i ∈ T.F) ∧
  out = trainFn T m o pilots refs batch`.
- `train_legal : ∀ T m adj, (∀ c ∈ T.F, adj c.2 c.1) → (train T m).Legal adj`.

Typical use: `rw [train_E T m (ord π) hF]`; reorder the expectations with `Dist.prod_E`,
`Dist.prod_E'` if the batch must be innermost or outermost; `haveI := cellInh (T.n_pos hF)`;
`simp only [trainFn_eq]`; then `first_records_uniform T.F (T.B o) hF hB (filter_subset _ _) m N g`.
A class with `T.B o = ∅` is never complete (`N > 0`).

## Shared lemmas (added after phase 1; see the header of `Basic.lean` for the current list)

`Basic.lean` (`import GenSort.Learner.Train.Basic`), all proved, nothing about `ord π`:

- expectations: `Dist.E_E_comm d d' f` (swap two nested expectations),
  `Dist.pi_E_mul_of_ne` (functions of two distinct coordinates of a `Dist.pi` factor);
- ranks: `rankAbove_nil`, `rankAbove_cons` (`rankAbove T (v :: l) x z ↔ (x ∉ T.N v ∧ z ∈ T.N v) ∨
  ((x ∈ T.N v ↔ z ∈ T.N v) ∧ rankAbove T l x z)`), `rankAbove_irrefl`, `rankAbove_asymm`,
  `rankAbove_trans`, `rankAbove_trichotomous`, `rankAbove_append_of_prefix` (if `x` is in no star
  of `l₁` and `z` is in one, then `rankAbove T (l₁ ++ l₂) x z`);
- table and slots: `Table.mem_B`, `Table.B_subset`, `Table.card_N_le`, `Table.N_subset_heads`, `Table.eq_of_head_star`,
  `Table.star_mem_of_N_nonempty`, `Table.slot_eq_some_iff`, `Table.slot_mem`,
  `Table.slot_eq_none_iff`, `Table.exists_slot`, `Table.slot_inj`;
- pilots: `pilotP T : ℝ := min h0 T.D / T.D`, `pilotDist_E` (`= pilotP * f true + (1 - pilotP) * f false`),
  `pilotDist_E_ite`, `pilotP_nonneg`, `pilotP_le_one`, `pilotP_mul_D_le` (`pilotP T * T.D ≤ h0`),
  `pilotP_le`, `pilotsDist_E_eval`, `pilotsDist_E_card` (`E #{a ∈ S | p (g a)} = |S| * pilotP`);
- records: `mem_recs`, `recs_sublist`, `length_recs_le`, `length_recs_eq_card`,
  `firstRecs_eq_getElem`, `firstRecs_mem`, `exists_pos_firstRecs` (distinct batch positions);
- scan order: `mem_scanOrder`, `scanOrder_nodup`, `scanOrder_pairwise`;
- scan: `scanList_nil/cons`, `scanCov_nil/cons`, `scanList_sublist`, `mem_of_mem_scanList`,
  `subset_scanCov`, `scanCov_subset`, `scanList_card`, `scanList_not_subset`,
  `scanList_N_nonempty`, `scanList_stars_nodup`;
- output: `trainFn_pilots` (simp), `trainFn_complete` (`complete = true ↔ N ≤ (recs …).length`),
  `trainOut_spec`.

## The seven fields of `TrainSpec` proved for `train` (phase 2)

`import GenSort.Learner.Train.BasicSpec` gives all seven (it imports the other files); each has
exactly the statement of its field, and `#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`.

| theorem | field | file |
|---|---|---|
| `train_legal` | `legal` | `Defs.lean` |
| `train_outs_spec` | `outs` | `BasicSpec.lean` |
| `train_pilots_card` | `pilots_card` | `BasicSpec.lean` |
| `train_pilots_in_stars` | `pilots_in_stars` | `BasicSpec.lean` |
| `train_flagged_cells` | `flagged_cells` | `BasicSpec.lean` |
| `train_incomplete` | `incomplete` | `BasicIncomplete.lean` |
| `train_cost` | `cost` | `BasicCost.lean` |

Helpers that may be reused: `trainFn_spec` (the `outs` conditions for every draw),
`card_flagged_le`, `batch_few_records` (Chernoff for the number of records), `ncard_records`,
`uniformOn_P_mem_B`, `exp_neg_31_8_le`, `card_batchCells_le`, `E_card_flagCells_le`,
`pairCells`, `headCells_subset`, `E_card_pairCells_le`, `E_sum_pairCells_le`, `trainComps_le`.
