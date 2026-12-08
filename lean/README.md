# Lean formalization of "Generalized Sorting with an Optimal Number of Comparisons"

Lean 4.36.0 with Mathlib (tag `v4.36.0`). Source paper: `../generalized-sorting-optimal-preprint.pdf`
(plain text in `paper/preprint.txt`).

- **What is stated:** `GenSort/Statements.lean`. It depends only on the model in `GenSort/Core/` and
  states the paper's results as Lean propositions. Start reading there.
- **What is proved:** `GenSort/Main.lean` proves every proposition of `Statements.lean` and defines
  the algorithm `sortAlg`.
- **How to build:** `scripts/build.sh` (syncs to `/scratch` and runs `lake build` there).
- **Rules used while writing it:** `AGENT_GUIDE.md`.

## The model

| Paper | Lean |
|---|---|
| graph `G` on `n` vertices, `m` edges | `G : SimpleGraph (Fin n)`, `m = G.edgeSet.ncard` |
| hidden order `π`, `x ≺ y` | position map `π : Equiv.Perm (Fin n)`, `π x < π y`; answers `ord π` |
| consecutive vertices adjacent | `IsHamOrder G π` |
| `h(G)` | `numHam G` |
| randomized algorithm | `Alg (Fin n) α`: a finite tree with `ret`, `query x y`, `rand k` (uniform draw from `Fin (k+1)`) |
| expected number of comparisons | `t.cost (ord π)`; every comparison node counts, no free repetitions |
| outputs `π` with certainty | `∀ a ∈ t.outs (ord π), a = π` |
| only edges are compared | `t.Legal G.Adj` (all nodes of the tree, on every branch) |
| fair random bits | `t.FairBits`; the limit on attempts is `Alg.limit b fb t` (`Core/Limit.lean`) |
| any randomized algorithm (lower bounds) | a mixture `μ : PMF (Alg V α)` with `mixCost`, `SortsMix` (`Core/Mix.lean`) |

An `Alg` tree is a mathematical object, not a program: the only thing the model enforces is that
the hidden order is accessed through `query` nodes. Probability is finite: `Dist Ω` is a weight
function on a finite type (`GenSort/Core/Dist.lean`).

## Paper to Lean

| Paper | Lean statement | Proof |
|---|---|---|
| Theorem 1.1 (comparisons, correctness) | `Theorem_1_1` | `theorem_1_1`; for the explicit algorithm: `sortAlg_spec` |
| Theorem 1.1 with fair bits (Section 9) | `Theorem_1_1_fair` | `theorem_1_1_fair` |
| Theorem 1.2 | `Theorem_1_2`, `Theorem_1_2_mix` | `theorem_1_2`, `theorem_1_2_mix` |
| Corollary 1.3 | `Corollary_1_3`, `Corollary_1_3_lower_mix` | `corollary_1_3`, `corollary_1_3_lower_mix` |
| Section 1.1, prediction stage for any order | `Prediction_Stage`, `Prediction_Stage_fair` | `prediction_stage`, `prediction_stage_fair` |
| Fact 2.1 (Chernoff) | | `chernoff_lower` |
| Fact 2.2 (Sauer–Shelah) | | `card_traces_le`, `sum_choose_le` |
| Fact 2.3 (linear dichotomies), form used | | `halfspace_patterns_ncard_le` |
| Lemma 2.4 (uniform deviation) | | `uniform_deviation` |
| Lemma 2.5 (leave one out) | | `leave_one_out` |
| Proposition 3.1 (score window) | | `score_window` |
| Lemma 3.2 (the learner) | `Lemma_3_2` (in `Assembly.lean`) | `lemma_3_2` |
| Lemma 4.1 (the fit) | `FitSpec.err` | `fit_spec` |
| Equations (1)–(4) | | `Round.sum_sqrt_tR_le`, `Round.sum_aR_Bc_le_DP`, … |
| Section 4.2 (copies) | `Table` | `mkTable` |
| Lemmas 5.1, 5.2 | `TrainSpec.miss` | `train_miss` |
| Lemma 5.3 | `TrainSpec.rankFlip_card`, `.marked_cells`, `.cost` | `train_spec` |
| Lemma 6.1, 6.2 | `ValidateSpec` | `validate_spec` |
| Theorem 8.1 (Algorithm R) | `Theorem_8_1` | `theorem_8_1`; for the explicit algorithm: `repair_spec` |
| Lemma 9.1 (limit on attempts) | `Lemma_9_1` | `lemma_9_1` |
| Lemma 10.1 | `Lemma_10_1`, `Lemma_10_1_mix` | `lemma_10_1`, `lemma_10_1_mix` |
| Proposition 11.2 | `Proposition_11_2` | `proposition_11_2` |

`Theorem_1_1`, `Theorem_8_1` and `Prediction_Stage` say "there is a tree". The trees are the
paper's algorithms: `sortAlg G` is the prediction stage (`predict`, with the learner
`theLearner`) followed by `repair`, and `sortAlg_spec`, `repair_spec` are stated for these
definitions. Whether `repair`, `train`, `validate`, `fit` are the paper's procedures is a matter
of reading their definitions; the statements do not depend on it.

## What is not formalized

- **Running time.** Theorem 1.1, Theorem 8.1 and Corollary 1.3 also say that the algorithms run
  in polynomial time (Section 9, "Model of computation" and "Time": `O(n⁴)` operations on words
  of `O(log n)` bits on every run). Nothing about running time is stated or proved. The
  algorithms are decision trees whose internal computations (for example "an order consistent
  with the answers") are chosen classically and are not given as programs; not even
  computability is claimed.
- **The number of random bits.** The paper bounds the draws by `R` (Table 4) and the bits read by
  `O(n³ log² n)`. `Lemma_9_1` is stated in terms of the number of draws on a run
  (`Alg.depthRand`) of an arbitrary tree, but no bound on the number of draws or bits of
  `sortAlg` is proved. Here each family of draws is one draw from a large product space, so the
  paper's count `R` and its draws "below `U` with `O(log n)` bits" are not mirrored.
- **Fact 2.3 in Cover's sharp form** `2 ∑_{j<d} C(N-1, j)`: only the bound `∑_{j≤d} C(N, j)` that
  the paper uses is proved.
- **Remarks without a number:** that a path needs a single comparison and the consequences
  `O(n)` for `m = O(n)` and `O(n log log n)` for `m = n (log n)^{O(1)}` (Section 1.1); in
  Section 11, `h(G) ≤ n ∏ deg v`, the inequality for chains of cliques, and the existence of the
  graphs of Proposition 11.2 with their Hamiltonian orders; the ancillary scripts.

## Things to know when reading the statements

- **Lower bounds.** `Theorem_1_2`, `Lemma_10_1` and the second half of `Corollary_1_3` are stated
  for `Alg` trees, which are finite (bounded runs, finitely branching draws); the `_mix` versions
  state them for arbitrary probability distributions over such trees, which covers every
  randomized comparison algorithm that halts on every run. Neither version requires the
  comparisons to be legal.
- **`Corollary_1_3`, second half:** the bound `n log₂(n/e)` is negative for `n ≤ 2`, so it says
  something only for `n ≥ 3`, as in the paper.
- **Every comparison is counted.** The paper counts repeated comparisons once; the upper bounds
  here hold without that.

## Deviations from the paper

- **Constants.** `h₀ = 144 C₀/τ` instead of `⌈288 C₀/(e τ)⌉`, `C_fit = 2^104` instead of `2^101`,
  `N = C₀ (q + 1)` without rounding, `C₁ = 6 C₀/τ + 32`; see `GenSort/Learner/Consts.lean`. The
  theorems only claim `O(·)` bounds.
- **Draws.** Each family of random draws (a batch, the pilots of a class, …) is one uniform draw
  from a product space rather than a sequence of small draws.
- **Lemma 9.1** is proved by induction on the tree with `R` the largest number of draws on a
  branch, not by the paper's coupling.
- Further local deviations are listed in the header comments of the files concerned.

## Remarks on the paper found while formalizing

No error was found in the paper. The following points are implicit or underspecified in the
text; each was settled in the formal proof as described.

- **Section 6, peers.** `μ_o` is undefined when no group of the owner `o` has a representative,
  and the proof of Lemma 6.1 (c) treats the pairs (cell, peer) of a class as exchangeable
  although the algorithm draws a peer only for records whose group has a representative. Here a
  peer is drawn (formally) at every batch position, which gives the same output distribution and
  makes the pairs independent and identically distributed.
- **Lemma 2.5** is applied with arc maps that must be acyclic for all values, including values of
  probability zero (for example a peer of a different owner). This is arranged in the
  definitions of the arc maps.
- **Lemma 6.1 (b).** Two groups of one owner can share a representative; "strictly before" is
  still irreflexive and asymmetric, which is all the argument needs.
- **Theorem 8.1.** That a nonempty chain has a last element on true runs, and the precise meaning
  of "the admissions do not depend on the random orders" (an admission sequence defined from
  `G`, the prediction and `π` alone), are left implicit.
- **Lemma 5.2.** The orderings `σ` of a set `I` of records may list two records with the same
  star; the linear encoding of ranks works for arbitrary lists.
- **Proposition 11.2.** If `k + 2 = n - 1` all vertices have degree `n - 1`, so the hubs are not
  determined by the degrees (any `k` vertices serve). "The unused edges determine the segments"
  is true but not proved in the text; the formal proof decodes an order one position at a time.
- **Unused hypotheses.** Lemma 2.4 does not need `ξ ≤ 1`. The upper bound of Proposition 11.2 does
  not use that hubs are adjacent to all vertices. Lemma 6.1 (a), (b) and Lemma 6.2 hold for every
  system and every oracle.

## Size and checks

About 17,800 lines of Lean in 83 files. `GenSort.lean` imports `Statements`, `Main` and `Sanity`,
so the default `lake build` checks everything. No `sorry`, no `axiom`, no `native_decide`, no
raised heartbeat or recursion limits; `#print axioms` on every theorem of `Main.lean` gives
`[propext, Classical.choice, Quot.sound]`. `GenSort/Sanity.lean` tests the model on two adjacent
vertices (one comparison sorts; Lemma 10.1 shows that one is needed).

## Review

The statements were reviewed against the paper by an independent reader before the proofs were
complete; its findings (a weaker first version of `Lemma_9_1`, the missing versions of the lower
bounds for unbounded algorithms, and an incomplete list of omissions) led to the present
`Statements.lean` and to the two sections above.
