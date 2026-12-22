import HROriginalKMSixArcTripleMaps
import HROriginalKMNamedPrincipalExt
import HROriginalKMPullbackTransportInv

/-! The true first-arc tensor triple is the native Scheme intersection
of its two designated arc pair opens, with both exact projections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcTripleNativeTensor

open HROriginalKMSixArcTripleMaps HROriginalKMSixArcTripleTensor HROriginalKMSixProductTriples
open HROriginalKMSixOldTripleCocycle HROriginalKMSixArcPairPrincipal HROriginalKMProductPrincipalOpen
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMPrincipalRingScheme HROriginalKMNamedPrincipalExt
open HROriginalKMPullbackTransportInv
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t : K)

theorem originalSixArcTensorTripleLeft_compare :
    (originalSixArcTripleProductEquiv K a b d t).toRingHom.comp (originalSixArcTripleFstRing K a b d t) =
      originalSixArcTripleTensorLeft K a b d t := by
  apply namedPrincipal_hom_ext (originalSixArcPairFstDen K t a b) (originalSixArcPairFstPrincipalEquiv K t a b)
    (originalSixArcPairFstMap K t a b) (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a b))
  have h := namedLeftToProduct_reads (originalSixArcPairFstDen K t a b) (originalSixArcPairFstDen K t a d)
    (originalSixArcPairFstMap K t a b) (originalSixArcPairFstPrincipalEquiv K t a b)
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a b))
  apply RingHom.ext
  intro x
  calc
    originalSixArcTripleProductEquiv K a b d t (originalSixArcTripleFstRing K a b d t (originalSixArcPairFstMap K t a b x)) =
        originalSixArcTripleProductEquiv K a b d t
          (algebraMap (firstArcTensor t (originalSixSurfaceWhole K a)) (originalSixArcTripleProductRing K a b d t) x) :=
      congrArg (originalSixArcTripleProductEquiv K a b d t) (DFunLike.congr_fun h x)
    _ = originalSixArcTripleTensorMap K a b d t x := originalSixArcTripleProductEquiv_reads K a b d t x
    _ = originalSixArcTripleTensorLeft K a b d t (originalSixArcPairFstMap K t a b x) :=
      (DFunLike.congr_fun (originalSixArcTripleTensorLeft_reads K a b d t) x).symm

theorem originalSixArcTensorTripleRight_compare :
    (originalSixArcTripleProductEquiv K a b d t).toRingHom.comp (originalSixArcTripleSndRing K a b d t) =
      originalSixArcTripleTensorRight K a b d t := by
  apply namedPrincipal_hom_ext (originalSixArcPairFstDen K t a d) (originalSixArcPairFstPrincipalEquiv K t a d)
    (originalSixArcPairFstMap K t a d) (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a d))
  have h := namedRightToProduct_reads (originalSixArcPairFstDen K t a b) (originalSixArcPairFstDen K t a d)
    (originalSixArcPairFstMap K t a d) (originalSixArcPairFstPrincipalEquiv K t a d)
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a d))
  apply RingHom.ext
  intro x
  calc
    originalSixArcTripleProductEquiv K a b d t (originalSixArcTripleSndRing K a b d t (originalSixArcPairFstMap K t a d x)) =
        originalSixArcTripleProductEquiv K a b d t
          (algebraMap (firstArcTensor t (originalSixSurfaceWhole K a)) (originalSixArcTripleProductRing K a b d t) x) :=
      congrArg (originalSixArcTripleProductEquiv K a b d t) (DFunLike.congr_fun h x)
    _ = originalSixArcTripleTensorMap K a b d t x := originalSixArcTripleProductEquiv_reads K a b d t x
    _ = originalSixArcTripleTensorRight K a b d t (originalSixArcPairFstMap K t a d x) :=
      (DFunLike.congr_fun (originalSixArcTripleTensorRight_reads K a b d t) x).symm

theorem originalSixArcTripleTensorPullback :
    IsPullback (exactSpecMap (originalSixArcTripleTensorLeft K a b d t))
      (exactSpecMap (originalSixArcTripleTensorRight K a b d t))
      (exactSpecMap (originalSixArcPairFstMap K t a b)) (exactSpecMap (originalSixArcPairFstMap K t a d)) := by
  refine pullback_transport_from_inverse (originalSixArcTripleProductPullback K a b d t)
    (exactSpecRingEquiv (originalSixArcTripleProductEquiv K a b d t))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, exactSpecRingEquiv, exactSpecMap, ← Spec.map_comp]
    have h : (originalSixArcTripleProductEquiv K a b d t).toCommRingCatIso.hom =
      CommRingCat.ofHom (originalSixArcTripleProductEquiv K a b d t).toRingHom := rfl
    rw [h, ← CommRingCat.ofHom_comp, originalSixArcTensorTripleLeft_compare]
  · simp only [Iso.refl_hom, Category.comp_id, exactSpecRingEquiv, exactSpecMap, ← Spec.map_comp]
    have h : (originalSixArcTripleProductEquiv K a b d t).toCommRingCatIso.hom =
      CommRingCat.ofHom (originalSixArcTripleProductEquiv K a b d t).toRingHom := rfl
    rw [h, ← CommRingCat.ofHom_comp, originalSixArcTensorTripleRight_compare]
  · simp
  · simp

#print axioms originalSixArcTensorTripleLeft_compare
#print axioms originalSixArcTensorTripleRight_compare
#print axioms originalSixArcTripleTensorPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcTripleNativeTensor
