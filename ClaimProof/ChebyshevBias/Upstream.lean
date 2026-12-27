module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
public import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

@[expose] public section

/-!
Upstream.lean — the two hypotheses used by the vendored proof, now discharged from the
unconditional OAI development (`OAI.NumberTheory.ExtendedRiemannHypothesis` and
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`) instead of being assumed as axioms.

The definition `PrimitiveDirichletLZerosOnLine` is verbatim from the source project
(`ToukoUrsin/chebyshev-bias`, itself from `lsernau/grh-lean`, Apache-2.0).
-/
namespace ChebyshevBias

/-- Every zero of a primitive Dirichlet `L`-function in the open critical strip lies on the
critical line. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Riemann Hypothesis (Mathlib's statement), from the unconditional OAI proof. -/
theorem riemannHypothesis : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- All elements of `OAI.NumberTheory.GRH.trivialZeros` are non-positive integers. -/
private lemma trivialZeros_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {n : ℤ} (hn : n ∈ OAI.NumberTheory.GRH.trivialZeros χ) : n ≤ 0 := by
  unfold OAI.NumberTheory.GRH.trivialZeros at hn
  split_ifs at hn with hq ho
  · rcases hn with ⟨m, rfl⟩
    omega
  · rcases hn with ⟨m, rfl⟩
    omega
  · rcases hn with ⟨m, rfl⟩
    omega

/-- GRH for primitive Dirichlet characters, from the unconditional OAI proof. -/
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine := by
  intro N _ χ hχ s h0 h1 hs
  refine OAI.NumberTheory.GRH.generalized_riemann_hypothesis N χ hχ s hs ?_
  rintro ⟨n, hn, hns⟩
  have hle : n ≤ 0 := trivialZeros_nonpos χ hn
  have h0n : (0 : ℝ) < (n : ℝ) := by
    have h := h0
    rw [← hns] at h
    simpa using h
  have hpos : (0 : ℤ) < n := by exact_mod_cast h0n
  omega

end ChebyshevBias
