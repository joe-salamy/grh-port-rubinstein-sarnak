module

public import Mathlib
public import ClaimProof.ChebyshevBias.Assembly
public import ClaimProof.ChebyshevBias.EF.SandwichB

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace ChebyshevBias

/-- The sandwich core, all hypotheses discharged (no axiom). -/
theorem sandwich_core : Iface.B_sandwich :=
  sandwich block_L2_A B_zero_sums omega_bounds a_b2R_iff a_block_cesaro

/-- Rubinstein–Sarnak Theorem 1.1 in the paper's own shape: residues as natural numbers
coprime to `q`. -/
theorem rubinstein_sarnak_unconditional (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ),
      HasLimitingLogDistribution (raceVector q (fun i => ((a i : ℕ) : ZMod q))) μ :=
  rubinstein_sarnak_nat
    (fun hGRH q _ r a ha => Assembly.rs_of_GRH' sandwich_core hGRH q r a ha)
    LFunction_eq_zero_re_of_isPrimitive q hq r a ha

/-- `π(⌊x⌋)` is the number of primes `p ≤ x` (real `x`, including `x < 0`). -/
theorem primeCounting_floor_eq_ncard (x : ℝ) :
    Nat.primeCounting ⌊x⌋₊ = Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 (Nat.lt_succ_iff.1 hlt)⟩
  · rintro ⟨hp, hle⟩
    exact ⟨Nat.lt_succ_iff.2 ((Nat.le_floor_iff' hp.ne_zero).2 hle), hp⟩

/-- `π(x; q, a)` is the number of primes `p ≤ x` with `p ≡ a (mod q)` (real `x`, including
`x < 0`). -/
theorem primeCountingMod_eq_ncard (x : ℝ) (q : ℕ) (a : ZMod q) :
    primeCountingMod x q a
      = Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ZMod q) = a} := by
  unfold primeCountingMod Nat.primeCountingMod
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hlt, hp, ha⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 (Nat.lt_succ_iff.1 hlt), ha⟩
  · rintro ⟨hp, hle, ha⟩
    exact ⟨Nat.lt_succ_iff.2 ((Nat.le_floor_iff' hp.ne_zero).2 hle), hp, ha⟩

/-- The Rubinstein–Sarnak statement with every project definition unfolded (Mathlib objects
only). -/
theorem rs_statement_unfolded (q r : ℕ) (a : Fin r → ZMod q) (μ : ProbabilityMeasure (Fin r → ℝ)) :
    HasLimitingLogDistribution (raceVector q a) μ ↔
    ∀ f : (Fin r → ℝ) →ᵇ ℝ, Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ZMod q) = a i} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ)))) := by
  have key : ∀ x : ℝ, raceVector q a x = fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ZMod q) = a i} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ)) := by
    intro x
    funext i
    show Real.log x / Real.sqrt x * ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ)
      - (Nat.primeCounting ⌊x⌋₊ : ℝ)) = _
    rw [primeCountingMod_eq_ncard, primeCounting_floor_eq_ncard]
  unfold HasLimitingLogDistribution
  simp only [key]

/-- Rubinstein–Sarnak Theorem 1.1, stated with Mathlib objects only (no project definition). -/
theorem rubinstein_sarnak_explicit (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), ∀ f : (Fin r → ℝ) →ᵇ ℝ,
      Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a i [MOD q]} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ)))) := by
  obtain ⟨μ, hμ⟩ := rubinstein_sarnak_unconditional q hq r a ha
  refine ⟨μ, ?_⟩
  have h := (rs_statement_unfolded q r (fun i => ((a i : ℕ) : ZMod q)) μ).1 hμ
  simpa only [ZMod.natCast_eq_natCast_iff] using h

end ChebyshevBias
