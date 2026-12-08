import GenSort.Core.Alg

/-!
# Random draws by fair bits, with a limit on attempts (Section 9, "Random draws")

The definitions behind Lemma 9.1.  A draw below `U = n + 1` reads `ℓ = ⌈log₂ U⌉` fair bits and
accepts their value if it is less than `U`.  At most `b` attempts are allowed per draw; if a
draw exhausts them, the run is abandoned and a fallback algorithm is run instead.

* `Alg.coins ℓ` — `ℓ` fair coin flips, read as a number below `2 ^ ℓ`.
* `Alg.bitsFor n` — the number `⌈log₂ (n + 1)⌉` of bits of one attempt.
* `Alg.attempt n k rest` — one attempt at a draw below `n + 1`.
* `Alg.sampler n k fb b` — the draw with at most `b` attempts.
* `Alg.limit b fb t` — the algorithm `t` with every uniform draw replaced by the limited sampler.
-/

namespace GenSort

namespace Alg

variable {V : Type} {α : Type}

/-- `ℓ` fair coin flips, read as a number below `2 ^ ℓ` (the first flip is the lowest bit). -/
def coins : ℕ → Alg V ℕ
  | 0 => ret 0
  | ℓ + 1 => rand 1 fun c => coins ℓ >>= fun v => ret (2 * v + (c : ℕ))

/-- The number of fair bits read by an attempt at a draw below `n + 1`: `⌈log₂ (n + 1)⌉`. -/
def bitsFor (n : ℕ) : ℕ := Nat.clog 2 (n + 1)

/-- One attempt at a uniform draw below `n + 1`: read `⌈log₂ (n + 1)⌉` fair bits, accept their
value `v` if `v < n + 1` and continue with `k v`; otherwise continue with `rest`. -/
def attempt (n : ℕ) (k : Fin (n + 1) → Alg V α) (rest : Alg V α) : Alg V α :=
  coins (bitsFor n) >>= fun v => if h : v < n + 1 then k ⟨v, h⟩ else rest

/-- A uniform draw below `n + 1` by rejection sampling with at most `b` attempts: continue with
`k i` on the accepted value `i`; if all `b` attempts fail, run `fb`. -/
def sampler (n : ℕ) (k : Fin (n + 1) → Alg V α) (fb : Alg V α) : ℕ → Alg V α
  | 0 => fb
  | b + 1 => attempt n k (sampler n k fb b)

/-- Run `t` with fair random bits only: every uniform draw is made by the rejection sampler with
at most `b` attempts; a draw that exhausts its attempts abandons the run, which continues with
the fallback `fb`. -/
def limit (b : ℕ) (fb : Alg V α) : Alg V α → Alg V α
  | ret a => ret a
  | query x y k => query x y fun c => limit b fb (k c)
  | rand n k => sampler n (fun i => limit b fb (k i)) fb b

end Alg

end GenSort
