/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Asymptotic Distribution of Powerful Numbers (Erdős–Szekeres, Bateman–Grosswald, and RH Error Improvement)

Verbatim definitions and statements from `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`), with `error_term_improvement_of_RH`
explicitly parameterized by `RiemannHypothesis`.
-/

@[expose] public section

namespace Nat

/-- A natural number `n` is `k`-full if every prime factor `p` of `n` satisfies `p^k ∣ n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

/-- A powerful (squarefull) number is a `2`-full natural number. -/
abbrev Powerful : ℕ → Prop := (2).Full

instance Powerful.decide : ∀ n, Decidable (Powerful n) := by
  intro n
  dsimp [Powerful, Full]
  apply Finset.decidableDforallFinset

end Nat

open Filter Asymptotics Real

namespace PowerfulNumbersDensity

/-- `Q(x)` is the number of powerful integers `n` with `1 ≤ n ≤ x`. -/
noncomputable abbrev Q (x : ℝ) : ℕ := {n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x}.ncard

/-- The leading constant `ζ(3/2) / ζ(3)`. -/
noncomputable abbrev A : ℝ := (riemannZeta (3 / 2)).re / (riemannZeta 3).re

/-- The second-order constant `ζ(2/3) / ζ(2)`. -/
noncomputable abbrev B : ℝ := (riemannZeta (2 / 3)).re / (riemannZeta 2).re

/-- Erdős and Szekeres [ES35]: `Q(x) = (ζ(3/2)/ζ(3)) x^(1/2) + O(x^(1/3))`. -/
theorem asymptotic_erdos_szekeres :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 3) := by
  sorry

/-- Bateman and Grosswald [BG58]: `Q(x) = A x^(1/2) + B x^(1/3) + O(x^(1/6))`. -/
theorem asymptotic_bateman_grosswald :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 6) := by
  sorry

/-- Conditional improvement on `1/6` assuming the Riemann Hypothesis (`δ = 1/294`). -/
theorem error_term_improvement_of_RH (hRH : RiemannHypothesis) :
    ∃ δ > (0 : ℝ),
      (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
        fun x => x ^ ((1 : ℝ) / 6 - δ) := by
  sorry

end PowerfulNumbersDensity
