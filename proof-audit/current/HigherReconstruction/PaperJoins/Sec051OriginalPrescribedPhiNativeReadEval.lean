import HigherReconstruction.PaperJoins.Sec051OriginalPrescribedPhiNativeMap

/- Named actual phi_loc between the true two native H1 quotients;
its read and dual evaluation are pointwise consequences of the literal
Cech and genuine original support comparisons. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open ResidueDual ResidueDual.Series D5Contact.Formal.Geometry IsLocalRing
open CechSupport CechSupport.Lift.OriginalReductionPC PrincipalExt PrincipalExt.InjectiveRead
universe u

-- Same proof budget as before, also available to the large dependent
-- binder declarations (1250 failed before the proof at jA).
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
variable {k R S M N D E : Type u} [Field k]
variable [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
variable [AddCommGroup N] [Module S N] [Module.Finite S N] [Module k N] [IsScalarTower k S N]
variable [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
variable [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E] [IsLocalRing (O k)]
variable (F : Parameter k (Stable R M) D)
variable (G : Parameter k (Stable S N) E)
variable (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
variable (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)
variable (phi : (Standard.C R M).A k ≃ₐ[k] (Standard.C S N).A k)
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

section ActualGamma
variable {E0 E1 E2 F0 F1 F2 : Type u}
variable [AddCommGroup E0] [Module (Subalgebra.center R ((Standard.C R M).A k)) E0]
variable [AddCommGroup E1] [Module (Subalgebra.center R ((Standard.C R M).A k)) E1]
variable [AddCommGroup E2] [Module (Subalgebra.center R ((Standard.C R M).A k)) E2]
variable (jA : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E0)
variable (fA : E0 →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E1)
variable (gA : E1 →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E2)
variable (pA : Function.Injective jA)
variable (hA0 : LinearMap.ker fA=LinearMap.range jA)
variable (hA1 : LinearMap.ker gA=LinearMap.range fA)
variable [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E0]

variable [AddCommGroup F0] [Module (Subalgebra.center S ((Standard.C S N).A k)) F0]
variable [AddCommGroup F1] [Module (Subalgebra.center S ((Standard.C S N).A k)) F1]
variable [AddCommGroup F2] [Module (Subalgebra.center S ((Standard.C S N).A k)) F2]
variable (jB : ((Standard.C S N).A k) →ₗ[(Subalgebra.center S ((Standard.C S N).A k))] F0)
variable (fB : F0 →ₗ[(Subalgebra.center S ((Standard.C S N).A k))] F1)
variable (gB : F1 →ₗ[(Subalgebra.center S ((Standard.C S N).A k))] F2)
variable (pB : Function.Injective jB)
variable (hB0 : LinearMap.ker fB=LinearMap.range jB)
variable (hB1 : LinearMap.ker gB=LinearMap.range fB)
variable [Module.Injective (Subalgebra.center S ((Standard.C S N).A k)) F0]

def originalIntrinsicGammaPhiRead51
    (z : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) l.t) fA gA hA1) :=
  (originalLiteralIntrinsicH1Read51 (t:=r.t) jB fB gB pB hB0 hB1).apply_symm_apply
    (originalLiteralCechPhi51 F G l r phi
      (originalLiteralIntrinsicH1Read51 (t:=l.t) jA fA gA pA hA0 hA1 z))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalIntrinsicGammaPhiDualEval51
    (w : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) l.t) fA gA hA1 →ₗ[k] k)
    (z : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) l.t) fA gA hA1) :=
  congrArg w ((originalIntrinsicGammaPhi51 F G l r phi jA fA gA pA hA0 hA1
    jB fB gB pB hB0 hB1).symm_apply_apply z)

#print axioms originalIntrinsicGammaPhi51
#print axioms originalIntrinsicGammaPhiRead51
#print axioms originalIntrinsicGammaPhiDualEval51
end ActualGamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
