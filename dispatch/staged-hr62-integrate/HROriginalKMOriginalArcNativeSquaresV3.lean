import HROriginalKMOriginalArcTensorPushouts
import HROriginalKMNativeSpecPushout

/-!
The true fiber products for the affine contraction target and each
original chart, with their already named arc and adic morphisms.
The next, separate step is gluing these verified chart products.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcNativeSquares

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare HROriginalKMOriginalWireArcRingPushout
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts HROriginalKMNativeSpecPushout
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E : Type u} [CommRing E]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)

theorem originalAffineTarget_arc_native_pullback (i : K) (hi : i ^ 2 = -1) :
    IsPullback (Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
      (Spec.map (CommRingCat.ofHom (affineArcFromDisk c)))
      (Spec.map (wireArcL K)) (Spec.map (wireArcR c)) :=
  (nativeSpec_of_ring_pushout (originalArc_affine_ring_pushout c i hi)).flip

theorem originalChart_arc_native_pullback :
    IsPullback (Spec.map (CommRingCat.ofHom (chartToFirstArcTensor c q)))
      (Spec.map (CommRingCat.ofHom (diskToFirstArcTensor c q)))
      (Spec.map (CommRingCat.ofHom (q.comp (originalBToSurface K))))
      (Spec.map (CommRingCat.ofHom (parameter c))) :=
  nativeSpec_of_ring_pushout (originalChart_arc_ring_pushout c q)

variable [CharZero K]

theorem originalChart_completion_native_pullback (i : K) (hi : i ^ 2 = -1) :
    IsPullback (Spec.map (CommRingCat.ofHom (firstArcToSecondArcTensor c q i hi)))
      (Spec.map (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi)))
      (Spec.map (CommRingCat.ofHom (affineTargetToFirstArc c q i hi)))
      (Spec.map (CommRingCat.ofHom (morphism c))) :=
  nativeSpec_of_ring_pushout (originalChart_completion_ring_pushout c q i hi)

#print axioms originalAffineTarget_arc_native_pullback
#print axioms originalChart_arc_native_pullback
#print axioms originalChart_completion_native_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcNativeSquares
