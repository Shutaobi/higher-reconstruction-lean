import HigherReconstruction.PaperJoins.Sec051OriginalGammaFullDualMaps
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


-- Point evaluation of the actual full-dual contragredient equation.
-- Its inferred type is the underlying equality of applications, not a
-- large equality between two higher-order equivalences or endomorphisms.
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
def originalCechToIntrinsicGammaDualSandwichAt51
    (a b : ((Standard.C R M).A k))
    (w : Loc.H t ((Standard.C R M).A k) →ₗ[k] k)
    (z : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) :=
  congrArg (fun v : Loc.H t ((Standard.C R M).A k) => w v)
    (originalIntrinsicGammaSandwichReadAt51 (t:=t) j f g hj h0 h1 a b z).symm

#print axioms originalCechToIntrinsicGammaDualSandwichAt51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
