import HigherReconstruction.PaperJoins.Sec052NativeGammaPrincipalRead
import HigherReconstruction.PaperJoins.Sec052CechOddPrincipalMark
import HigherReconstruction.PaperJoins.Sec052NativeDirectReadSameFactor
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
variable {P : Pack k ((Standard.C R M).A k)}


variable {t : R}
variable (l : Lift (Standard.actual (T:=R) (M:=M) k) P.chart)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Assemble the checked canonical-scope identity at ANY genuine original
Γ prefix, before selecting the canonical injective prefix.  The only
parameter p is a true injective exact prefix, whose existence on this
actual H0 is already constructed. No coefficient comparison premise. -/
def originalNativeGammaDirectScopeAtPrefix52
    (s : OriginalMCMCoefficientStatement51 k R M P l.t)
    (p : originalActualInjectivePrefix51 (k:=k) (R:=R) (M:=M)) :=
  letI : Algebra (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k) :=
    originalCentreAlgebra51 R ((Standard.C R M).A k)
  letI : IsScalarTower R (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k) :=
    originalCentreScalarTower51 R ((Standard.C R M).A k)
  let rd := @gammaCechForActualPrefix52 k R
    (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k)
    iK iR inferInstance ikR inferInstance inferInstance inferInstance inferInstance inferInstance
    (originalLiteralH0CentreIsNoetherian51 k R M) l.t p
  nativeDirectReadMatchesFactor52 s.geometric.e (originalOddIntoLiteralH0Dual51 s) rd
    (originalLiteralCechPrincipalRead52 l) Omega.unwrap (originalCechOddPrincipalMark52 l s)

#print axioms originalNativeGammaDirectScopeAtPrefix52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
