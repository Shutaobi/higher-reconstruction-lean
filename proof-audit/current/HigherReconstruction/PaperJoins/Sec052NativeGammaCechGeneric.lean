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
section Generic
variable {k R Z B : Type u} [iK : Field k] [iR : CommRing R] [iZ : CommRing Z]
  [ikR : Algebra k R] [iRZ : Algebra R Z]
  [iB : AddCommGroup B] [iRB : Module R B] [iZB : Module Z B]
  [tower : IsScalarTower R Z B] [nz : IsNoetherianRing Z]

/- Completely generic original center/base/numerator. No stable algebra
  name, Pack, or chosen resolution is unfolded in this declaration. -/
set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
def gammaCechForActualPrefix52 (t : R) (p : NativeFieldInjectivePrefix51 Z B) :=
  @actualGammaToBaseCechLinear51 k R Z B p.E p.F p.G iK iR iZ ikR iRZ
    iB iRB iZB tower
    p.EGroup p.EModule p.FGroup p.FModule p.GGroup p.GModule
    t p.j p.f p.g p.hj p.h0 p.h1 nz p.EInjective
end Generic

#print axioms gammaCechForActualPrefix52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
