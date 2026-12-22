import HROriginalKMSixCompletedTripleMaps
import HROriginalKMNamedPrincipalExt
import HROriginalKMPullbackTransportInv

/-! The true completed tensor triple is the native Scheme intersection
of its two designated completed pair opens, with both exact projections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedTripleNativeTensor

open HROriginalKMSixCompletedTripleMaps HROriginalKMSixCompletedTripleTensor HROriginalKMSixCompletedProductTriples
open HROriginalKMSixOldTripleCocycle HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal HROriginalKMProductPrincipalOpen
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMPrincipalRingScheme HROriginalKMNamedPrincipalExt
open HROriginalKMPullbackTransportInv
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t i : K) (hi : i ^ 2 = -1)

theorem originalSixCompletedTensorTripleLeft_compare :
    (originalSixCompletedTripleProductEquiv K a b d t i hi).toRingHom.comp (originalSixCompletedTripleFstRing K a b d t i hi) =
      originalSixCompletedTripleTensorLeft K a b d t i hi := by
  apply namedPrincipal_hom_ext (originalSixCompletedPairFstDen K t a b i hi) (originalSixCompletedPairFstPrincipalEquiv K t a b i hi)
    (originalSixCompletedPairFstMap K t a b i hi) (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a b i hi))
  have h := namedLeftToProduct_reads (originalSixCompletedPairFstDen K t a b i hi) (originalSixCompletedPairFstDen K t a d i hi)
    (originalSixCompletedPairFstMap K t a b i hi) (originalSixCompletedPairFstPrincipalEquiv K t a b i hi)
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a b i hi))
  apply RingHom.ext
  intro x
  calc
    originalSixCompletedTripleProductEquiv K a b d t i hi (originalSixCompletedTripleFstRing K a b d t i hi (originalSixCompletedPairFstMap K t a b i hi x)) =
        originalSixCompletedTripleProductEquiv K a b d t i hi
          (algebraMap (secondCompletedArcTensor t (originalSixSurfaceWhole K a) i hi) (originalSixCompletedTripleProductRing K a b d t i hi) x) :=
      congrArg (originalSixCompletedTripleProductEquiv K a b d t i hi) (DFunLike.congr_fun h x)
    _ = originalSixCompletedTripleTensorMap K a b d t i hi x := originalSixCompletedTripleProductEquiv_reads K a b d t i hi x
    _ = originalSixCompletedTripleTensorLeft K a b d t i hi (originalSixCompletedPairFstMap K t a b i hi x) :=
      (DFunLike.congr_fun (originalSixCompletedTripleTensorLeft_reads K a b d t i hi) x).symm

theorem originalSixCompletedTensorTripleRight_compare :
    (originalSixCompletedTripleProductEquiv K a b d t i hi).toRingHom.comp (originalSixCompletedTripleSndRing K a b d t i hi) =
      originalSixCompletedTripleTensorRight K a b d t i hi := by
  apply namedPrincipal_hom_ext (originalSixCompletedPairFstDen K t a d i hi) (originalSixCompletedPairFstPrincipalEquiv K t a d i hi)
    (originalSixCompletedPairFstMap K t a d i hi) (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a d i hi))
  have h := namedRightToProduct_reads (originalSixCompletedPairFstDen K t a b i hi) (originalSixCompletedPairFstDen K t a d i hi)
    (originalSixCompletedPairFstMap K t a d i hi) (originalSixCompletedPairFstPrincipalEquiv K t a d i hi)
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a d i hi))
  apply RingHom.ext
  intro x
  calc
    originalSixCompletedTripleProductEquiv K a b d t i hi (originalSixCompletedTripleSndRing K a b d t i hi (originalSixCompletedPairFstMap K t a d i hi x)) =
        originalSixCompletedTripleProductEquiv K a b d t i hi
          (algebraMap (secondCompletedArcTensor t (originalSixSurfaceWhole K a) i hi) (originalSixCompletedTripleProductRing K a b d t i hi) x) :=
      congrArg (originalSixCompletedTripleProductEquiv K a b d t i hi) (DFunLike.congr_fun h x)
    _ = originalSixCompletedTripleTensorMap K a b d t i hi x := originalSixCompletedTripleProductEquiv_reads K a b d t i hi x
    _ = originalSixCompletedTripleTensorRight K a b d t i hi (originalSixCompletedPairFstMap K t a d i hi x) :=
      (DFunLike.congr_fun (originalSixCompletedTripleTensorRight_reads K a b d t i hi) x).symm

theorem originalSixCompletedTripleTensorPullback :
    IsPullback (exactSpecMap (originalSixCompletedTripleTensorLeft K a b d t i hi))
      (exactSpecMap (originalSixCompletedTripleTensorRight K a b d t i hi))
      (exactSpecMap (originalSixCompletedPairFstMap K t a b i hi)) (exactSpecMap (originalSixCompletedPairFstMap K t a d i hi)) := by
  refine pullback_transport_from_inverse (originalSixCompletedTripleProductPullback K a b d t i hi)
    (exactSpecRingEquiv (originalSixCompletedTripleProductEquiv K a b d t i hi))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, exactSpecRingEquiv, exactSpecMap, ← Spec.map_comp]
    have h : (originalSixCompletedTripleProductEquiv K a b d t i hi).toCommRingCatIso.hom =
      CommRingCat.ofHom (originalSixCompletedTripleProductEquiv K a b d t i hi).toRingHom := rfl
    rw [h, ← CommRingCat.ofHom_comp, originalSixCompletedTensorTripleLeft_compare]
  · simp only [Iso.refl_hom, Category.comp_id, exactSpecRingEquiv, exactSpecMap, ← Spec.map_comp]
    have h : (originalSixCompletedTripleProductEquiv K a b d t i hi).toCommRingCatIso.hom =
      CommRingCat.ofHom (originalSixCompletedTripleProductEquiv K a b d t i hi).toRingHom := rfl
    rw [h, ← CommRingCat.ofHom_comp, originalSixCompletedTensorTripleRight_compare]
  · simp
  · simp

#print axioms originalSixCompletedTensorTripleLeft_compare
#print axioms originalSixCompletedTensorTripleRight_compare
#print axioms originalSixCompletedTripleTensorPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedTripleNativeTensor
