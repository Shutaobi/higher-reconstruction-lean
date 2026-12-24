import HigherReconstruction.PaperJoins.Sec051OriginalGammaRawEndPointRead
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {t : R}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable {E F G : Type u}
    [AddCommGroup E] [Module (Subalgebra.center R ((Standard.C R M).A k)) E] [AddCommGroup F] [Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [AddCommGroup G] [Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E) (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F) (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E] [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) F]




-- Literal original left/right sandwich read at one actual H¹ element.
-- This is solely application of R-restriction to the raw read equality.
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
def originalIntrinsicGammaSandwichReadAt51 (a b : ((Standard.C R M).A k))
    (z : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) :=
  let rd := originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1
  let v := originalCentralSandwichLinear51 R ((Standard.C R M).A k) a b
  let eq := originalIntrinsicGammaRawEndReadAt51 (t:=t) j f g hj h0 h1 v z
  let hv := originalCentreSandwichRestrictsToActualR51 R ((Standard.C R M).A k) a b
  eq.trans (congrArg
    (fun w : Module.End R ((Standard.C R M).A k) => Loc.onH t ((Standard.C R M).A k) w (rd z))
    hv)

#print axioms originalIntrinsicGammaSandwichReadAt51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
