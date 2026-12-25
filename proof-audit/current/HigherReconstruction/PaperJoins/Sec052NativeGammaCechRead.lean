import HigherReconstruction.PaperJoins.Sec052NativeGammaCechGeneric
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
set_option maxRecDepth 6500 in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalNativeGammaCechRead52 (t : R) :=
  letI : Algebra (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k) :=
    originalCentreAlgebra51 R ((Standard.C R M).A k)
  letI : IsScalarTower R (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k) :=
    originalCentreScalarTower51 R ((Standard.C R M).A k)
  @gammaCechForActualPrefix52 k R
    (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k)
    iK iR inferInstance ikR inferInstance inferInstance inferInstance inferInstance inferInstance
    (originalLiteralH0CentreIsNoetherian51 k R M)
    t (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M))

#print axioms originalNativeGammaCechRead52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
