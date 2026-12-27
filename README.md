# port-rubinstein-sarnak

Unconditional formalisation of **Rubinstein–Sarnak (1994), Theorem 1.1**: the normalised
prime-race vector is a limiting logarithmic distribution.

## The theorem

Let `q ≥ 1` and let `a₁, …, a_r` be natural numbers coprime to `q` (reduced residue classes
mod `q`; they need not be distinct). For `x ≥ 2` put

```
E(x)_i = (log x / √x) · (φ(q) · π(x; q, a_i) − π(x))      (i < r),
```

where `π(x; q, a)` counts the primes `p ≤ x` with `p ≡ a (mod q)` and `π(x)` counts all primes
`p ≤ x`. The theorem says that there is a Borel probability measure `μ` on `ℝ^r` such that

```
(1 / log X) · ∫₂^X f(E(x)) dx/x  →  ∫ f dμ     (X → ∞)
```

for every bounded continuous `f : ℝ^r → ℝ`. No linear-independence hypothesis is assumed.
This is the exact statement of `Claim.lean` (`rubinstein_sarnak_explicit`).

## Provenance (port)

The proof is ported from the Lean 4 project
[ToukoUrsin/chebyshev-bias](https://github.com/ToukoUrsin/chebyshev-bias) at commit
`f3995eb837e1779b263407de8be5465353ffbbce` (Copyright 2026 Touko Ursin, Apache License 2.0).
Its licence and notice are kept in `ClaimProof/LICENSE-chebyshev-bias` and
`ClaimProof/NOTICE-chebyshev-bias`. The proof in that repository was written by AI agents
(Anthropic's Claude) under the direction of Touko Ursin and was checked by the Lean kernel.

The port carries the import closure of `ChebyshevBias.Assembly.rs_of_GRH'` (together with
`ChebyshevBias.EF.SandwichB`, which provides the unconditional sandwich core) under
`ClaimProof/ChebyshevBias/` and its vendored `Zeta23` dependency under `ClaimProof/Zeta23/`
(from [anthropics/formal-math](https://github.com/anthropics/formal-math), Zeta23, Apache-2.0;
see `ClaimProof/LICENSE-zeta23` and `ClaimProof/NOTICE-zeta23`). Imports are rewritten to the
module system (`module`, `public import`, `@[expose] public section`). The port to the module
system needed the same mechanical fixes recorded by the earlier `port-wintner-psi` unit for
this repository: `import all Mathlib.Basic.Real.Basic` beside the `open private Real.add`
local-irreducibility blocks in Zeta23, and a few explicit `public import`s that legacy
non-module files previously saw transitively.

The source project's headline theorem `ChebyshevBias.rubinstein_sarnak` / `rubinstein_sarnak_coprime`
is stated over project definitions (`HasLimitingLogDistribution`, `raceVector`,
`primeCountingMod`). The port states the same theorem with all definitions unfolded as
`rubinstein_sarnak_explicit`, exactly as in the source's `ChebyshevBias/Main.lean`.

## How the hypothesis is discharged

In the source repository the theorem depends on one axiom in `ChebyshevBias/Upstream.lean`:
`LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine` (GRH for primitive
Dirichlet characters, copied from `lsernau/grh-lean`). The same file also declares
`riemannHypothesis : RiemannHypothesis`, used by other theorems in the repository.

This port removes both axioms. `ClaimProof/ChebyshevBias/Upstream.lean` proves them from the
unconditional OAI Lean development:

* `riemannHypothesis` is `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`
  (`OAI.NumberTheory.ExtendedRiemannHypothesis.Main`);
* `LFunction_eq_zero_re_of_isPrimitive` is obtained from
  `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`
  (`OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`), which places every
  primitive Dirichlet `L`-zero outside the explicitly listed trivial zeros on `Re s = 1/2`.
  For `0 < Re s < 1`, a trivial zero cannot occur because every element of
  `OAI.NumberTheory.GRH.trivialZeros χ` is a non-positive integer.

Finally `ClaimProof/RubinsteinSarnak.lean` assembles the unconditional `sandwich_core` and
`Assembly.rs_of_GRH'` and unfolds the definitions to prove `rubinstein_sarnak_explicit`;
`ClaimProof.lean` repeats that declaration so that it matches `Claim.lean` byte for byte.
The only axioms remaining in the proof are Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`.

## Scope note

As the source project's README stresses, this is Rubinstein–Sarnak's *limiting logarithmic
distribution* theorem (Theorem 1.1). The separate statement that the logarithmic density of
`{n : π(n; 4, 3) > π(n; 4, 1)}` exists with `1/2 < δ < 1` (Rubinstein–Sarnak's Theorem 1.2)
is a further statement about that distribution, uses a linear-independence hypothesis not
assumed here, and is not proved by this port. Nor does this port claim the weak
`unconditional_chebyshev_bias` density statement of Formal Conjectures.

## Provenance

The conditional argument is ported from https://github.com/ToukoUrsin/chebyshev-bias at commit f3995eb837e1779b263407de8be5465353ffbbce. Took the files needed for the Rubinstein-Sarnak theorem from ChebyshevBias/ and the project's vendored copy of Zeta23 (anthropics/formal-math, directory zeta23, commit db8472ee0fe3ebea21765160a6e3a04f5eaba4c5, itself partly derived from AlexKontorovich/PrimeNumberTheoremAnd and Mathlib), all Apache-2.0. Ignoring module headers, imports and blank lines, 131 of the vendored files are identical to that commit. Changes: imports converted to the Lean module system; small comment or section edits in two Zeta23 tactic files; ChebyshevBias/Upstream.lean rewritten so that its two axioms (RH, and GRH for primitive Dirichlet characters, with statements originally copied from lsernau/grh-lean) are now proved from the OAI.NumberTheory.ExtendedRiemannHypothesis and OAI.NumberTheory.GRH development; the final theorem and its unfolding lemmas moved from ChebyshevBias/Main.lean to RubinsteinSarnak.lean; and a short file AssemblyWintner.lean assembled from the source's assembly results. Its licence and notices are in `ClaimProof/`.
