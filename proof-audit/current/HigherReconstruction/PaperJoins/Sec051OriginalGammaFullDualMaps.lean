import HigherReconstruction.PaperJoins.Sec051OriginalGammaSandwichReadLaw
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


/- Two-sided precomposition on the FULL intrinsic k-dual. This is a map
from the actual induced chain maps, not a transported centralizer. -/
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
def intrinsicGammaDualAct51 (a b : ((Standard.C R M).A k)) : Module.End k ((H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) →ₗ[k] k) where
  toFun w := w.comp (intrinsicGammaSandwich51 (t:=t) j f g hj h0 h1 a b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalCechToIntrinsicGammaDual51 : ((Loc.H t ((Standard.C R M).A k)) →ₗ[k] k) ≃ₗ[k] ((H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) →ₗ[k] k) :=
  (originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1).symm.arrowCongr
    (LinearEquiv.refl k k)
#print axioms intrinsicGammaDualAct51
#print axioms originalCechToIntrinsicGammaDual51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
