import HigherReconstruction.PaperJoins.Sec051GenericActualCrossNativeEndNaturalFromRealizedPhi
import HigherReconstruction.PaperJoins.Sec051OriginalIntrinsicGammaPhiNativeRealization
import HigherReconstruction.PaperJoins.Sec051GenericGivenPhiRawActionAndDualForwardPoints

/- Original phi-twisted full-dual action, with the original actual
b(-a) operators on both native H1 resolutions. -/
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
variable [iE0 : AddCommGroup E0] [modE0 : Module (Subalgebra.center R ((Standard.C R M).A k)) E0]
variable [iE1 : AddCommGroup E1] [modE1 : Module (Subalgebra.center R ((Standard.C R M).A k)) E1]
variable [iE2 : AddCommGroup E2] [modE2 : Module (Subalgebra.center R ((Standard.C R M).A k)) E2]
variable (jA : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E0)
variable (fA : E0 →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E1)
variable (gA : E1 →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E2)
variable (pA : Function.Injective jA)
variable (hA0 : LinearMap.ker fA=LinearMap.range jA)
variable (hA1 : LinearMap.ker gA=LinearMap.range fA)
variable [injE0 : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E0]

variable [iF0 : AddCommGroup F0] [modF0 : Module (Subalgebra.center S ((Standard.C S N).A k)) F0]
variable [iF1 : AddCommGroup F1] [modF1 : Module (Subalgebra.center S ((Standard.C S N).A k)) F1]
variable [iF2 : AddCommGroup F2] [modF2 : Module (Subalgebra.center S ((Standard.C S N).A k)) F2]
variable (jB : ((Standard.C S N).A k) →ₗ[(Subalgebra.center S ((Standard.C S N).A k))] F0)
variable (fB : F0 →ₗ[(Subalgebra.center S ((Standard.C S N).A k))] F1)
variable (gB : F1 →ₗ[(Subalgebra.center S ((Standard.C S N).A k))] F2)
variable (pB : Function.Injective jB)
variable (hB0 : LinearMap.ker fB=LinearMap.range jB)
variable (hB1 : LinearMap.ker gB=LinearMap.range fB)
variable [injF0 : Module.Injective (Subalgebra.center S ((Standard.C S N).A k)) F0]

variable [injE1 : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E1]
variable [injF1 : Module.Injective (Subalgebra.center S ((Standard.C S N).A k)) F1]

-- Actual specified phi square through its already proved native
-- semilinear realization (1298). No original base-ring read maps occur.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalIntrinsicGammaPhiActionAt51
    (a b : ((Standard.C R M).A k))
    (x : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) l.t) fA gA hA1) :=
  let A := ((Standard.C R M).A k)
  let B := ((Standard.C S N).A k)
  let Z := Subalgebra.center R A
  let W := Subalgebra.center S B
  let τ := algebraMap R Z l.t
  let σ := algebraMap S W r.t
  let α := originalLiteralCentrePhi53 phi
  let v := originalLiteralCentrePhiNumerator53 phi
  let given := originalIntrinsicGammaPhi51 F G l r phi
    jA fA gA pA hA0 hA1 jB fB gB pB hB0 hB1
  let real := originalIntrinsicGammaPhiNativeRealization51 F G l r phi sA sB
    jA fA gA pA hA0 hA1 jB fB gB pB hB0 hB1
  let aZ := originalCentralSandwichLinear51 R A a b
  let bW := originalCentralSandwichLinear51 S B (phi a) (phi b)
  let noethW : IsNoetherianRing W := originalLiteralH0CentreIsNoetherian51 k S N
  @specifiedNativePhiEndNaturalAt51 Z W inferInstance inferInstance α.toRingHom τ σ
    A E0 E1 E2 B F0 F1 F2
    inferInstance inferInstance iE0 modE0 iE1 modE1 iE2 modE2
    inferInstance inferInstance iF0 modF0 iF1 modF1 iF2 modF2
    jA fA gA pA hA0 hA1 jB fB gB pB hB0 hB1
    injE0 injE1 injF0 injF1 noethW
    v given real aZ bW
    (actualCentrePhiNumeratorSandwichPoint51 R S phi a b)
    x

#print axioms originalIntrinsicGammaPhiActionAt51
end ActualGamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
