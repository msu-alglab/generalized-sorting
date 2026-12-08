# Guide for everyone working on this formalization

Goal: a Lean 4 + Mathlib formalization of the results of
`/workspace/generalized-sorting-optimal-preprint.pdf` (plain text: `paper/preprint.txt`).
The contract is `GenSort/Statements.lean`; the model is `GenSort/Core/*.lean`. Read those first.

## Layout

- `GenSort/Core/Alg.lean`     randomized comparison trees `Alg V α`, `E`, `cost`, `outs`, `Legal`
- `GenSort/Core/Dist.lean`    finite distributions `Dist Ω` (`E`, `P`, `pi`, `iid`, `uniformOn`, ...), `NDist`
- `GenSort/Core/Sample.lean`  `Alg.sample`, `Alg.askList`, `Alg.askSet`
- `GenSort/Core/Order.lean`   `ord π`, `IsHamOrder`, `numHam`, `Sorts`
- `GenSort/Statements.lean`   the paper's results as `Prop`s (frozen)
- `GenSort/Tools/*.lean`      probability and combinatorics tools (Section 2 of the paper)
- one directory per larger module (`LowerBound/`, `Repair/`, `Learner/`, ...)

## Building (always in /scratch, never in /workspace)

    GS_NAME=<yourname> /workspace/lean/scripts/build.sh GenSort.Your.Module

This syncs `/workspace/lean` to a private copy `/scratch/gensort-<yourname>` and runs
`lake build` there. The full log is `/scratch/gensort-logs/build-<yourname>.log`.
Edit sources only under `/workspace/lean`. Run one build at a time. Never run `lake update`,
never install anything, never touch `/scratch/gensort-lean/.lake`.
A file that imports only `Mathlib`-level things builds in a few seconds, so compile after every
lemma or two.

## Rules

1. **Statements are frozen.** Do not change the statement of any theorem or definition you were
   given (in `Statements.lean`, in `Core/`, or as a stub in your own file). If a statement is
   false, vacuous, or unusable, stop and report that with a concrete reason or counterexample.
   Never weaken a statement and never add a hypothesis to make a proof go through.
2. **No hypothesis creep.** A fact that is hard to prove becomes its own lemma. It never becomes
   an extra assumption of the theorem that needs it.
3. **No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`** in finished work.
   Check every main theorem with `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`
   may appear. If you must stop early, leave clearly named lemmas with `sorry` and list them in
   your report; an honest `sorry` is better than a weakened theorem.
4. **Own your files only.** Edit only the files or directory you were assigned. Do not edit
   `Core/`, `Statements.lean`, `GenSort.lean`, or another module. If you need a general lemma about
   `Alg` or `Dist` that is missing, prove it in your own files (in `namespace GenSort`) and mention
   it in your report so that it can be moved later.
5. **Do not raise limits to hide problems.** No `maxHeartbeats` above 400000 and no `maxRecDepth`
   changes; split the proof into lemmas instead.
6. **Search Mathlib, do not recall it.** Lemma names change. Grep
   `/scratch/gensort-lean/.lake/packages/mathlib/Mathlib`, use `#check`, `exact?`, `apply?`,
   `rw?`, and confirm a name before relying on it. Toolchain: Lean 4.36.0, Mathlib tag v4.36.0.
7. **Small steps.** Many short lemmas; files under about 1200 lines; split into several files in
   your directory when needed. Put temporary experiments in `/scratch/gensort-<yourname>-tmp/`, not
   in the repository.
8. **Fidelity to the paper.** Follow the paper's argument where practical. If you find a gap or
   an error in the paper's proof, say so precisely in your report, and repair the argument if you
   can without changing the frozen statement.

## Conventions

- `Dist.P d p` uses classical decidability; `Dist.P_def` converts to a sum for any instance.
  `Dist.pi` and `Dist.iid` need `DecidableEq` on the index type (it is there for `Fin N`).
  Use the `classical` tactic inside proofs; avoid `open Classical` at file level, since it causes
  instance mismatches with `Fin`.
- Counts inside statements use `Set.ncard` so that no decidability instance appears in them.
- `ord π x y = true` iff `π x < π y` iff `x ≺ y`; `π` is the position map.

## Report (when you finish or stop)

List: the files you wrote, the names of the main theorems, the `#print axioms` output for each,
every remaining `sorry` (ideally none), every place where you deviated from the paper's argument
and why, and anything in the paper that looked wrong or underspecified.
