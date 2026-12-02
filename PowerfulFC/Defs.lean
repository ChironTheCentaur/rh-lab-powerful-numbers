module

public import Mathlib



/-!
# `Nat.Full` and `Nat.Powerful`, copied from formal-conjectures

Verbatim from google-deepmind/formal-conjectures `FormalConjecturesForMathlib/Data/Nat/Full.lean`
(commit `ea8e3e19`): the definitions and their `Decidable` instances only. formal-conjectures is on another toolchain and cannot be imported,
so the statement is checked by text (`controls/powerful_fc_fidelity.py`).
-/

@[expose] public section

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

instance Powerful.decide : ∀ n, Decidable (Powerful n) := by
  intro n
  dsimp [Powerful, Full]
  apply Finset.decidableDforallFinset

end Nat
