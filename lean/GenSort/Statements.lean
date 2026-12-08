import GenSort.Core.Sample
import GenSort.Core.Order
import GenSort.Core.Limit
import GenSort.Core.Mix

/-!
# The results of the paper, as Lean propositions

This file is the contract of the formalization.  It depends only on the model in
`GenSort/Core` and states the results of

  *Generalized Sorting with an Optimal Number of Comparisons*

as propositions.  Each of them is proved in `GenSort/Main.lean` (see there for the theorem
names).  Nothing in this file may be changed to make a proof easier.

Conventions (see `GenSort/Core`):

* vertices are `Fin n`; a graph is `G : SimpleGraph (Fin n)`; `m = G.edgeSet.ncard`;
* the hidden order is its position map `π : Equiv.Perm (Fin n)`, and `x ≺ y` iff `π x < π y`;
* `IsHamOrder G π`: vertices at consecutive positions are adjacent (the promise);
* `Alg (Fin n) α`: randomized comparison algorithms; `t.cost (ord π)` is the expected number of
  comparisons on the hidden order `π`, counting every comparison (no free repetitions);
  `t.outs (ord π)` is the set of possible outputs; `t.Legal G.Adj` says that every comparison
  in the tree is between adjacent vertices.

What is *not* stated here:

* **Running time.**  Theorems 1.1 and 8.1 and Corollary 1.3 of the paper also say that the
  algorithms run in polynomial time.  The model measures comparisons and random draws only; an
  `Alg` tree is a mathematical object, not a program, and no operation count is stated.
* **The number of random bits** read by the algorithm of Theorem 1.1.  `Lemma_9_1` and
  `Theorem_1_1_fair` cover the part of Section 9 that concerns comparisons: the uniform draws
  can be replaced by fair random bits with a limit on attempts, at the cost of less than one
  comparison in expectation.

The lower bounds are stated twice: for `Alg` trees, which are finite, and (`_mix`) for arbitrary
probability distributions over such trees, which covers every randomized comparison algorithm
that halts on every run (`GenSort/Core/Mix.lean`).
-/

namespace GenSort



/-- **Theorem 1.1** (comparisons and correctness).  There is a randomized algorithm that, for
every graph `G` with `n ≥ 2` vertices and `m` edges and every order `π` in which consecutive
vertices are adjacent, makes only legal comparisons, outputs `π` on every run, and makes
`O(n log(2 + m/n))` comparisons in expectation. -/
def Theorem_1_1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ t : Alg (Fin n) (Equiv.Perm (Fin n)),
      t.Legal G.Adj ∧
      ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
        (∀ a ∈ t.outs (ord π), a = π) ∧
        t.cost (ord π) ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n)

/-- **Theorem 1.2.**  For all `n` and `m` with `5n ≤ m ≤ C(n, 2)` there is a graph with `n`
vertices and `m` edges on which every randomized algorithm that always outputs `π` makes at
least `(1/6) n log₂(2 + m/n)` comparisons in expectation for some order `π`.  (The algorithm is
not even required to make legal comparisons only.) -/
def Theorem_1_2 : Prop :=
  ∀ n m : ℕ, 5 * n ≤ m → m ≤ n.choose 2 →
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ t : Alg (Fin n) (Equiv.Perm (Fin n)), Sorts G t →
        ∃ π : Equiv.Perm (Fin n), IsHamOrder G π ∧
          (1 / 6 : ℝ) * n * Real.logb 2 (2 + (m : ℝ) / n) ≤ t.cost (ord π)

/-- **Lemma 10.1.**  Every randomized algorithm that always outputs `π` makes at least
`log₂ h(G)` comparisons in expectation for some Hamiltonian order `π`. -/
def Lemma_10_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : Alg (Fin n) (Equiv.Perm (Fin n))),
    Sorts G t → 0 < numHam G →
      ∃ π : Equiv.Perm (Fin n), IsHamOrder G π ∧ Real.logb 2 (numHam G) ≤ t.cost (ord π)

/-- **Corollary 1.3.**  Generalized sorting can be solved with `O(n log n)` comparisons in
expectation, which is optimal up to a constant factor already for the complete graph: there
every algorithm needs `n log₂(n / e)` comparisons in expectation for some order. -/
def Corollary_1_3 : Prop :=
  (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ t : Alg (Fin n) (Equiv.Perm (Fin n)),
      t.Legal G.Adj ∧
      ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
        (∀ a ∈ t.outs (ord π), a = π) ∧ t.cost (ord π) ≤ C * n * Real.log n) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ t : Alg (Fin n) (Equiv.Perm (Fin n)), Sorts (⊤ : SimpleGraph (Fin n)) t →
    ∃ π : Equiv.Perm (Fin n), (n : ℝ) * Real.logb 2 (n / Real.exp 1) ≤ t.cost (ord π))

/-! ### Fair random bits (Section 9) -/

/-- **Lemma 9.1** (the limit on attempts).  `Alg.limit b fb t` (defined in
`GenSort/Core/Limit.lean`) runs `t` with fair random bits only: a draw below `U` reads
`⌈log₂ U⌉` fair bits and accepts their value if it is less than `U`, with at most `b` attempts;
a draw that exhausts them abandons the run, and the fallback `fb` is run instead (in the paper:
compare all `m` edges).  If `t` makes at most `R` draws on every run, the fallback makes at most
`M` comparisons on every run, and `(M + 1)(R + 1) ≤ 2^b` (the paper takes
`b = ⌈log₂ ((m + 1)(R + 1))⌉`), then the limit adds less than one comparison in expectation,
every output is an output of `t` or of the fallback, and the limit does not increase the
expectation of a nonnegative quantity that vanishes on the outputs of the fallback (in the
paper: the number of wrong predictions, as an abandoned run outputs the true directions). -/
def Lemma_9_1 : Prop :=
  ∀ (V α : Type) (t fb : Alg V α) (M b : ℕ), fb.FairBits →
    (M + 1) * (t.depthRand + 1) ≤ 2 ^ b →
      (Alg.limit b fb t).FairBits ∧
      (∀ adj : V → V → Prop, t.Legal adj → fb.Legal adj → (Alg.limit b fb t).Legal adj) ∧
      (∀ o : V → V → Bool, (Alg.limit b fb t).outs o ⊆ t.outs o ∪ fb.outs o) ∧
      (∀ o : V → V → Bool, fb.maxCost o ≤ M → (Alg.limit b fb t).cost o < t.cost o + 1) ∧
      (∀ (o : V → V → Bool) (g : α → ℝ), (∀ a, 0 ≤ g a) → (∀ a ∈ fb.outs o, g a = 0) →
        (Alg.limit b fb t).E o g ≤ t.E o g)

/-- **Theorem 1.1 with fair random bits.**  The algorithm of Theorem 1.1 can be run with fair
random bits read one at a time, with the same guarantees. -/
def Theorem_1_1_fair : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ t : Alg (Fin n) (Equiv.Perm (Fin n)),
      t.FairBits ∧ t.Legal G.Adj ∧
      ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
        (∀ a ∈ t.outs (ord π), a = π) ∧
        t.cost (ord π) ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n)

/-! ### Lower bounds for mixtures of trees -/

/-- **Lemma 10.1 for every randomized algorithm.**  The same bound for a mixture of comparison
trees (`GenSort/Core/Mix.lean`), that is, for every randomized comparison algorithm that halts on
every run, with no bound on the length of its runs. -/
def Lemma_10_1_mix : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (μ : PMF (Alg (Fin n) (Equiv.Perm (Fin n)))),
    SortsMix G μ → 0 < numHam G →
      ∃ π : Equiv.Perm (Fin n), IsHamOrder G π ∧
        ENNReal.ofReal (Real.logb 2 (numHam G)) ≤ mixCost μ (ord π)

/-- **Theorem 1.2 for every randomized algorithm**: the lower bound of Theorem 1.2 for mixtures
of comparison trees. -/
def Theorem_1_2_mix : Prop :=
  ∀ n m : ℕ, 5 * n ≤ m → m ≤ n.choose 2 →
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ μ : PMF (Alg (Fin n) (Equiv.Perm (Fin n))), SortsMix G μ →
        ∃ π : Equiv.Perm (Fin n), IsHamOrder G π ∧
          ENNReal.ofReal ((1 / 6 : ℝ) * n * Real.logb 2 (2 + (m : ℝ) / n)) ≤ mixCost μ (ord π)

/-- **The lower half of Corollary 1.3 for every randomized algorithm**: on the complete graph,
every mixture of comparison trees needs `n log₂(n / e)` comparisons in expectation for some
order. -/
def Corollary_1_3_lower_mix : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ μ : PMF (Alg (Fin n) (Equiv.Perm (Fin n))),
    SortsMix (⊤ : SimpleGraph (Fin n)) μ →
      ∃ π : Equiv.Perm (Fin n),
        ENNReal.ofReal ((n : ℝ) * Real.logb 2 (n / Real.exp 1)) ≤ mixCost μ (ord π)

/-! ### Repair (Section 8) -/

/-- A prediction assigns a direction to every edge: `p x y = true` says that `x` is predicted to
come before `y`.  It need not be acyclic. -/
def IsPrediction {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool) : Prop :=
  ∀ x y, G.Adj x y → p x y = !p y x

/-- `w`: the number of edges whose predicted direction is wrong.  Each edge is counted once, as
the pair `(x, y)` with `x ≺ y`. -/
noncomputable def numWrong {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  {e : Fin n × Fin n | G.Adj e.1 e.2 ∧ π e.1 < π e.2 ∧ p e.1 e.2 = false}.ncard

/-- `s_u = |S_u|`: the number of neighbours of `u` that the prediction puts before `u` and that
truly precede `u`. -/
noncomputable def numTruePred {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (u : Fin n) : ℕ :=
  {x : Fin n | G.Adj x u ∧ p x u = true ∧ π x < π u}.ncard

/-- **Theorem 8.1.**  From a prediction with `w` wrong edges, Algorithm R outputs `π` on every
run and makes at most `2w + 4n + 5 ∑_u ln(1 + s_u) ≤ 2w + 4n + 5n ln(1 + m/n)` comparisons in
expectation. -/
def Theorem_8_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n → Fin n → Bool), IsPrediction G p →
    ∃ t : Alg (Fin n) (Equiv.Perm (Fin n)),
      t.Legal G.Adj ∧
      ∀ π : Equiv.Perm (Fin n), IsHamOrder G π →
        (∀ a ∈ t.outs (ord π), a = π) ∧
        t.cost (ord π) ≤ 2 * numWrong G p π + 4 * n + 5 * ∑ u, Real.log (1 + numTruePred G p π u) ∧
        (2 * numWrong G p π + 4 * n + 5 * ∑ u, Real.log (1 + numTruePred G p π u) : ℝ) ≤
          2 * numWrong G p π + 4 * n + 5 * n * Real.log (1 + (G.edgeSet.ncard : ℝ) / n)

/-- **The prediction stage** (Sections 1.1 and 3).  The prediction stage never uses that
consecutive vertices are adjacent: on every graph whose edges are directed by a total order `π`,
it outputs a prediction after `O(n log(2 + m/n))` comparisons in expectation, with
`O(n log(2 + m/n))` wrong edges in expectation. -/
def Prediction_Stage : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ t : Alg (Fin n) (Fin n → Fin n → Bool),
      t.Legal G.Adj ∧
      ∀ π : Equiv.Perm (Fin n),
        (∀ p ∈ t.outs (ord π), IsPrediction G p) ∧
        t.cost (ord π) ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) ∧
        t.E (ord π) (fun p => (numWrong G p π : ℝ))
          ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n)

/-- **The prediction stage with fair random bits** (Lemma 9.1, last sentence): the limit on
attempts does not increase the expected number of wrong predictions, so the prediction stage
keeps its guarantees when it reads fair random bits only. -/
def Prediction_Stage_fair : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ t : Alg (Fin n) (Fin n → Fin n → Bool),
      t.FairBits ∧ t.Legal G.Adj ∧
      ∀ π : Equiv.Perm (Fin n),
        (∀ p ∈ t.outs (ord π), IsPrediction G p) ∧
        t.cost (ord π) ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n) ∧
        t.E (ord π) (fun p => (numWrong G p π : ℝ))
          ≤ C * n * Real.log (2 + (G.edgeSet.ncard : ℝ) / n)

/-! ### Open problems section (Section 11) -/

/-- **Proposition 11.2.**  Let `1 ≤ k ≤ n - 3`.  Every graph whose degree sequence has `k`
entries `n - 1` and `n - k` entries `k + 2` consists of `k` vertices adjacent to all others and
a 2-regular graph on the remaining `n - k` vertices, and has
`log₂ h(G) ≤ (k + 1) log₂ n + (2k + 1) log₂(2k + 1) + k + 1`. -/
def Proposition_11_2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k + 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (Finset.univ.val.map fun v => G.degree v) =
        Multiset.replicate k (n - 1) + Multiset.replicate (n - k) (k + 2) →
    (∃ H : Finset (Fin n), H.card = k ∧ (∀ v ∈ H, ∀ u, u ≠ v → G.Adj v u) ∧
      ∀ v ∉ H, {u : Fin n | u ∉ H ∧ G.Adj v u}.ncard = 2) ∧
    Real.logb 2 (numHam G) ≤
      (k + 1) * Real.logb 2 n + (2 * k + 1) * Real.logb 2 (2 * k + 1) + k + 1

end GenSort
