import HigherReconstruction.PaperJoins.Sec051OriginalGammaPointDirectMapTypeAlignment
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u

-- Same approved budget, before *any* actual dependent binder.
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {k R M : Type u}
variable [ik : Field k] [iR : CommRing R] [ikR : Algebra k R]
variable [IsLocalRing R] [iNoeth : IsNoetherianRing R]
variable [iM : AddCommGroup M] [iRM : Module R M] [iFin : Module.Finite R M]
variable [ikM : Module k M] [itower : IsScalarTower k R M]
variable {t : R}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable {E F G : Type u}
variable [iE : AddCommGroup E] [iZE : Module (Subalgebra.center R ((Standard.C R M).A k)) E]
variable [iF : AddCommGroup F] [iZF : Module (Subalgebra.center R ((Standard.C R M).A k)) F]
variable [iG : AddCommGroup G] [iZG : Module (Subalgebra.center R ((Standard.C R M).A k)) G]
variable (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E)
variable (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F)
variable (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
variable (hj : Function.Injective j)
variable (h0 : LinearMap.ker f = LinearMap.range j)
variable (h1 : LinearMap.ker g = LinearMap.range f)
variable [injE : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]
variable [injF : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) F]
variable {P : Pack k ((Standard.C R M).A k)}

-- The actual terminal TYPE alone; no proof supplied here and no inferred
-- enormous Pi telescope. Reuse the exact previously checked act and K-module.
def originalIntrinsicGammaPointTarget51
    (s : OriginalMCMCoefficientStatement51 k R M P t) : Type u :=
  let X := H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1
  let iX : AddCommGroup X := inferInstance
  let modX : Module k X :=
    @actualGammaCoeffKModule51 k R (Subalgebra.center R ((Standard.C R M).A k)) E F G
      ik iR inferInstance ikR inferInstance iE iZE iF iZF iG iZG t f g h1
  let act := @originalGammaPointActAligned51 k R M ik iR ikR iM iRM ikM itower
    t E F G iE iZE iF iZF iG iZG j f g hj h0 h1 injE injF
  @ActualFullDualPointCoefficient51 k (Module.End R (R × M))
    (Clean R ((Standard.C R M).A k)) X
    ik inferInstance inferInstance inferInstance inferInstance iX modX
    ((Standard.C R M).data k) P act
    ((centrePrincipal51 R ((Standard.C R M).A k) t).radical =
      centreJac51 R ((Standard.C R M).A k))
    (fun d => ActualGammaMarkedReadLaw51 (k:=k) (R:=R)
      (Z:=(Subalgebra.center R ((Standard.C R M).A k))) (B:=((Standard.C R M).A k))
      t j f g h1 d (originalLiteralGeometricGammaMarkFn51 s))

#print axioms originalIntrinsicGammaPointTarget51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
