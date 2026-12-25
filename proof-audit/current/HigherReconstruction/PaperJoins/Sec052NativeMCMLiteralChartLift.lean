import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientProposition

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian cechKModule51
universe u
variable {K S R M : Type u} [Field K]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K S R]
    [IsScalarTower K S M] [IsScalarTower K R M] [IsAdicComplete (maximalIdeal R) R]
    (h : Hyp S R) (p : Depth.Parameters S 4) (depth : Depth.AtLeast R (Module.End R (R × M)) 3)
    (small : DimensionAtMostOne (singularPrimes R))
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1500000 in
/-- The actual original lift, transported to the literal H⁰ chart with
the SAME numerator mark used by Proposition 5.1. -/
def originalMCMNativeLiteralChartLift52 :
  let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
  Lift (Standard.actual (T:=R) (M:=M) K) (Standard.target K L res).chart := by
  let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
  let P : Pack K ((Standard.C R M).A K) :=
    _root_.HigherReconstruction.FiniteQuotient.Standard.target K L res
  let β : Stable R M ≃ₐ[K] ((Standard.C R M).A K) := Standard.actual K
  let Q : Parameter K (Stable R M) P.R := (Standard.source K L res).chart
  let l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M) Q :=
    originalMCMParameterLift51 K h p (Depth.generator depth) small res
  have mark (x : Stable R M) : P.chart.q (β x) = Q.q x :=
    congrArg Q.q (β.symm_apply_apply x)
  refine ⟨l.t,l.mem,?_⟩
  exact (mark _).trans l.marked

#print axioms originalMCMNativeLiteralChartLift52
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
