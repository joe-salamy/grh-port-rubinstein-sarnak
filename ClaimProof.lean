module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
public import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
public import ClaimProof.ChebyshevBias.Upstream
public import ClaimProof.RubinsteinSarnak

@[expose] public section

/-! Proofs: the same declarations as Claim.lean (same names, same types), proved. Do not import Claim. -/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

/-- Rubinstein–Sarnak (1994), Theorem 1.1, unconditional (ported from the conditional proof in
`ToukoUrsin/chebyshev-bias`; its GRH axiom is discharged by
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`). -/
theorem rubinstein_sarnak_explicit (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), ∀ f : (Fin r → ℝ) →ᵇ ℝ,
      Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a i [MOD q]} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ)))) :=
  ChebyshevBias.rubinstein_sarnak_explicit q hq r a ha
