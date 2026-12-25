import HigherReconstruction.PaperJoins.Sec052OriginalNativeGammaCoefficient
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCechToAlgebraicOmega

/-! Concrete marks on the chosen native Γ prefix. No independent read
equivalence or compatibility law on the new HH coefficient is supplied. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
open PrincipalExt PrincipalExt.InjectiveRead
attribute [local instance] Series.isLocal Series.isNoetherian cechKModule51
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] actualGammaCoeffKModule51
universe u
variable {k R M : Type u} [iK : Field k] [iR : CommRing R] [ikR : Algebra k R]
    [iLocal : IsLocalRing R] [iNoeth : IsNoetherianRing R] [iM : AddCommGroup M]
    [iRM : Module R M] [iFin : Module.Finite R M] [ikM : Module k M]
    [itower : IsScalarTower k R M]
variable {P : Pack k ((Standard.C R M).A k)}


variable (l : Lift (Standard.actual (T:=R) (M:=M) k) P.chart)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1300000 in
def originalLiteralCechPrincipalRead52 :=
  (originalStableToH0Cech51 (R:=R) (M:=M) k l.t).symm.trans
    (unreducedCechToPrincipal51 (Standard.actual (T:=R) (M:=M) k) P.chart l)

#print axioms originalLiteralCechPrincipalRead52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
