import HigherReconstruction.PaperJoins.Sec051ActualLiteralPhiCentreCofinalData
import HigherReconstruction.PaperJoins.Sec051OriginalPrescribedPhiNativeReadEval
import HigherReconstruction.PaperJoins.Sec051ActualRealizationOfGivenIntrinsicPhi

/- The printed φ_loc is now realized on the real centre-power torsion
complexes. Same given ordinary φ and same q as originalLiteralH0PhiEveryWord53;
no geometric normalization is required to commute with arbitrary φ. -/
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
variable {P : Pack k ((Standard.C R M).A k)}
variable {Q : Pack k ((Standard.C S N).A k)}
variable (sA : OriginalMCMCoefficientStatement51 k R M P l.t)
variable (sB : OriginalMCMCoefficientStatement51 k S N Q r.t)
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

variable [Module.Injective (Subalgebra.center S ((Standard.C S N).A k)) F1]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
def originalIntrinsicGammaPhiNativeRealization51 :=
  letI : IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) :=
    originalLiteralH0CentreIsNoetherian51 k R M
  letI : IsNoetherianRing (Subalgebra.center S ((Standard.C S N).A k)) :=
    originalLiteralH0CentreIsNoetherian51 k S N
  realizeSpecifiedGammaMapByActualLifts51 (k:=k) (R:=R) (S:=S)
    (Z:=(Subalgebra.center R ((Standard.C R M).A k)))
    (W:=(Subalgebra.center S ((Standard.C S N).A k)))
    (originalLiteralCentrePhi53 phi) l.t r.t
    jA fA gA pA hA0 hA1 jB fB gB pB hB0 hB1
    (originalLiteralCentrePhiNumerator53 phi)
    (originalLiteralCechPhi51 F G l r phi)
    (originalIntrinsicGammaPhi51 F G l r phi jA fA gA pA hA0 hA1 jB fB gB pB hB0 hB1)
    (originalIntrinsicGammaPhiRead51 F G l r phi jA fA gA pA hA0 hA1 jB fB gB pB hB0 hB1)
    (originalLiteralCechPhiCofinalCenterData53 F G l r phi sA sB)

#print axioms originalIntrinsicGammaPhiNativeRealization51
end ActualGamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
