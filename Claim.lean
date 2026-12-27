module

public import Mathlib

@[expose] public section

/-! Statement of record (Palomar's Challenge): Theorem 1.1 of Rubinstein–Sarnak,
*Chebyshev's bias*, Experiment. Math. 3 (1994), WITHOUT its GRH hypothesis.
Mathlib imports only; the theorem ends in `:= by sorry`. -/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

/-- **Rubinstein–Sarnak (1994), Theorem 1.1.** For every `q ≥ 1` and every `r`-tuple
`a₁, …, a_r` of natural numbers coprime to `q` (reduced residue classes mod `q`, not assumed
distinct), the normalised prime-race vector
`E(x) = (log x / √x) · (φ(q) · π(x; q, a_i) − π(x))_{i ≤ r}`
has a limiting logarithmic distribution: there is a Borel probability measure `μ` on `ℝ^r`
such that `(1 / log X) · ∫₂^X f(E(x)) dx/x → ∫ f dμ` as `X → ∞` for every bounded continuous
`f : ℝ^r → ℝ`. -/
theorem rubinstein_sarnak_explicit (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), ∀ f : (Fin r → ℝ) →ᵇ ℝ,
      Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a i [MOD q]} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ)))) := by
  sorry
