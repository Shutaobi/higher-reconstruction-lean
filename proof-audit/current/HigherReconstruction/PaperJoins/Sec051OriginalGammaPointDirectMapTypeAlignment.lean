import HigherReconstruction.PaperJoins.Sec051FullDualPointwiseCoefficientTransport
import HigherReconstruction.PaperJoins.Sec051OriginalGammaFullDualPointEvaluation
import HigherReconstruction.PaperJoins.Sec051OriginalLiteralGammaFractionMarkAndAction
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u

attribute [local instance] cechKModule51

section Expected
variable {k R A X : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra R A] [AddCommGroup X] [Module k X]

-- The exact shape of the generic assembler's J1 input, at its own
-- explicit scalar-restriction instance.
abbrev FullDualPointJ1InputType51 (t : R) :=
  originalCechOmega51 k R A t ≃ₗ[k] (X →ₗ[k] k)

abbrev FullDualPointActInputType51 :=
  A → A → Module.End k (X →ₗ[k] k)
end Expected

variable {k R M : Type u} [ik : Field k] [iR : CommRing R] [ikR : Algebra k R]
    [IsLocalRing R] [iNoeth : IsNoetherianRing R] [iM : AddCommGroup M] [iRM : Module R M]
    [iFin : Module.Finite R M] [ikM : Module k M] [itower : IsScalarTower k R M]
variable {t : R}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable {E F G : Type u}
    [iE : AddCommGroup E] [iZE : Module (Subalgebra.center R ((Standard.C R M).A k)) E]
    [iF : AddCommGroup F] [iZF : Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [iG : AddCommGroup G] [iZG : Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E)
    (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F)
    (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [injE : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]
    [injF : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) F]


-- Only direct source-to-declared-type alignment, no giant assembly or
-- giant inferred remaining telescope. A pass verifies the instance
-- terms coincide; failure identifies which exact map type needs work.
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

def originalGammaPointJ1Aligned51 :
    @FullDualPointJ1InputType51 k R ((Standard.C R M).A k)
      (H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1)
      ik iR ikR inferInstance inferInstance inferInstance
      (@actualGammaCoeffKModule51 k R (Subalgebra.center R ((Standard.C R M).A k)) E F G
        ik iR inferInstance ikR inferInstance iE iZE iF iZF iG iZG t f g h1) t :=
    @originalCechToIntrinsicGammaDual51 k R M ik iR ikR iNoeth iM iRM iFin ikM itower
      t E F G iE iZE iF iZF iG iZG j f g hj h0 h1 injE

def originalGammaPointActAligned51 :
    @FullDualPointActInputType51 k ((Standard.C R M).A k)
      (H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1)
      ik inferInstance
      (@actualGammaCoeffKModule51 k R (Subalgebra.center R ((Standard.C R M).A k)) E F G
        ik iR inferInstance ikR inferInstance iE iZE iF iZF iG iZG t f g h1) :=
    @intrinsicGammaDualAct51 k R M ik iR ikR iM iRM ikM itower
      t E F G iE iZE iF iZF iG iZG j f g hj h0 h1 injE injF

#print axioms originalGammaPointJ1Aligned51
#print axioms originalGammaPointActAligned51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
