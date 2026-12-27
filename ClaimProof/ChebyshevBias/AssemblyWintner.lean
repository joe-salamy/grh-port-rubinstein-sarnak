module

public import ClaimProof.ChebyshevBias.Iface
public import ClaimProof.ChebyshevBias.Abstract.B2R
public import ClaimProof.ChebyshevBias.EF.Cutoffs
public import ClaimProof.ChebyshevBias.EF.FT
public import ClaimProof.ChebyshevBias.EF.GammaTermB
public import ClaimProof.ChebyshevBias.EF.ZeroSums
public import ClaimProof.ChebyshevBias.EF.SmoothZeta
public import ClaimProof.ChebyshevBias.EF.BlockL2A
public import ClaimProof.ChebyshevBias.EF.OutZeta
public import ClaimProof.ChebyshevBias.EF.SandwichB
public import ClaimProof.ChebyshevBias.Wintner

@[expose] public section

set_option linter.all false

open MeasureTheory Filter Topology

namespace ChebyshevBias.Assembly

theorem gammaTerm_bound : Iface.B_gammaTerm_bound := b_gammaTerm_bound testK_smooth

theorem smoothEF_zeta' : Iface.B_smoothEF_zeta :=
  smoothEF_zeta testK_smooth paperFT_testK omega_bounds gammaTerm_bound

theorem out_zeta' (hs : Iface.B_sandwich) : Iface.B_out_zeta :=
  out_zeta hs smoothEF_zeta' smoothPsi_sandwich B_onLine_zeta B_localCount_zeta

/-- Wintner, conditional form. -/
theorem wintner_of_RH' (hs : Iface.B_sandwich) (hRH : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure ℝ, HasLimitingDistribution wintnerFun μ :=
  wintner_of_RH (out_zeta' hs) hRH

end ChebyshevBias.Assembly

namespace ChebyshevBias

/-- the sandwich core, all hypotheses discharged (no axiom) -/
theorem sandwich_core : Iface.B_sandwich :=
  sandwich block_L2_A B_zero_sums omega_bounds a_b2R_iff a_block_cesaro

end ChebyshevBias
