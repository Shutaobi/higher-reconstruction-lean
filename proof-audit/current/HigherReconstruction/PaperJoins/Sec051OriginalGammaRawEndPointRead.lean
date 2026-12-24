import HigherReconstruction.PaperJoins.Sec051OriginalGammaCanonicalMapsAndLiteralSquare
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




-- One point of the previously verified actual read-action law. The chosen
-- genuine lift witnesses are EXACTLY the ones used by the already checked
-- actualGammaEndFromInjectives51. No new linear package or generic read-law
-- telescope is instantiated on the high-dimensional original ring.
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
def originalIntrinsicGammaRawEndReadAt51
    (v : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] ((Standard.C R M).A k))
    (z : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) :=
  let h := actualFirstTwoInjectiveLifts51 j f hj h0 v
  let u0 := Classical.choose h
  let h' := Classical.choose_spec h
  let u1 := Classical.choose h'
  let hu := Classical.choose_spec h'
  (originalIntrinsicH1ReadLaws51 (t:=t) j f g hj h0 h1).2
    v u0 u1 hu.1 hu.2 z

#print axioms originalIntrinsicGammaRawEndReadAt51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
