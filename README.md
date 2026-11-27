# Powerful numbers up to x in Lean 4: Erdős–Szekeres and Bateman–Grosswald (formal-conjectures' statements)

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-26; v0.2.0 adds Bateman–Grosswald, 2026-11-27.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The result is listed only because the Lean kernel checks it here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The theorem

A number is powerful if every prime dividing it divides it at least twice. Erdős and Szekeres (1935): the count Q(x)
of powerful numbers up to x satisfies Q(x) = A √x + O(x^{1/3}) with A = ζ(3/2)/ζ(3).

```lean
open Filter Asymptotics Real

theorem PowerfulNumbersDensity.asymptotic_erdos_szekeres :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 3)
```

This statement, `Q`, `A`, `B`, the `open` line, and `Nat.Full` / `Nat.Powerful` are, token for token, those of
google-deepmind/formal-conjectures (`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean` and
`FormalConjecturesForMathlib/Data/Nat/Full.lean`, commit `ea8e3e19`, where the proof is `sorry`). formal-conjectures
is on another Lean toolchain and cannot be imported, so the statement is checked by text
(`controls/powerful_fc_fidelity.py`). No hypothesis: no RH, no GRH.

Proof (about 400 lines, `PowerfulFC/`): every powerful n is uniquely a²b³ with b squarefree, so
Q(x) = Σ_{b ≤ x^{1/3}, b squarefree} ⌊√(x/b³)⌋; replacing each floor by √x/b^{3/2} costs at most x^{1/3}+1, the tail
Σ_{b > K} b^{-3/2} ≤ 2/√K telescopes, and Σ μ²(b) b^{-3/2} = ζ(3/2)/ζ(3) (`LeanClassics.SquarefreeLSeries`). The
bound holds with constant 5 for x ≥ 1.

The mathematics is classical; the formal proof is ours.

## Bateman–Grosswald (v0.2.0)

Bateman and Grosswald (1958): Q(x) = A √x + B x^{1/3} + O(x^{1/6}) with B = ζ(2/3)/ζ(2).

```lean
theorem PowerfulNumbersDensity.asymptotic_bateman_grosswald :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 6)
```

Also formal-conjectures' statement token for token (same file and commit, proof `sorry`), checked by the same script.
No hypothesis. Proof: Q(x) = Σ_{d ≤ x} μ(d) S(x/d⁶) with S(y) = #{(a, b) : a²b³ ≤ y}. The hyperbola method
(`PowerfulFC/Hyperbola`, with ζ partial sums in the strip from `ZetaPartial`) gives S(y) = ζ(3/2)√y + ζ(2/3)y^{1/3}
minus two sawtooth sums, which van der Corput's second-derivative bound (`PsiSum`) on dyadic blocks (`Dyadic`) makes
O(y^{1/7}); summing over d with the Möbius tails gives the x^{1/6} error (`BatemanGrosswald`).

## Other Lean work we know of (searched 2026-11-26)

| where | what it has |
|---|---|
| google-deepmind/formal-conjectures `Wikipedia/PowerfulNumbersDensity.lean` | the statement, proof `sorry`, no `formal_proof` link |
| senamakel/conjectures-lean | a scoping note for the error term, "not started" |
| LeanPool/lean-pool | the a²b³ decomposition and summability lemmas, no counting asymptotic |
| atlas-lean, openai/math, plby/lean-proofs, teal-sea/zeta-lab, PNT+, Mathlib | powerful-number definitions and lemmas, no counting asymptotic |
| this package | formal-conjectures' exact statements (both), proved |

Searched by GitHub code search (default branches only) and formal-conjectures' PR list. "None found" is a search
result with those limits, not proof that nothing exists.

## What is in the package

The import closure of the result, 24 modules (7400 lines of Lean) under their original module names.
Only Mathlib (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at build time. Source commit: `82b1847b0298e3ace8ca5b3643fa50af20b82c66`.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module), then:

* `AxiomAudit.lean`: 105 `#print axioms` lines. PASS needs every one to report only standard axioms, and the
  set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
* `controls/PowerfulFCPlant.lean`: 15 false variants (wrong exponents and constants across both chains) that must fail
  at exactly the expected lines, beside true statements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

On Windows, clone with `git clone -c core.autocrlf=false ...` when checking a pinned older commit; `main` carries a
.gitattributes that keeps exact bytes.

Statement fidelity against formal-conjectures itself (needs a clone of it):

```
git clone https://github.com/google-deepmind/formal-conjectures FC
git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
python3 -I controls/powerful_fc_fidelity.py FC --self-test
```
