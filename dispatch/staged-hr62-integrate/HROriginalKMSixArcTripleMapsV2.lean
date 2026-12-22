import HROriginalKMSixArcTripleTensor
import HROriginalKMSixArcPairSwap
import HROriginalKMOriginalArcChartFunctorLaws

/-! The two honest pair maps and the cyclic transition of the actual
old triples, after the actual Cartan tensor. These are literally its
functor on certified original maps. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcTripleMaps

open CategoryTheory
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap
open HROriginalKMSixProductTriples HROriginalKMSixOldTripleRotate HROriginalKMSixOldTripleCocycle HROriginalKMSixPairSwapRing
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartFunctorLaws
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t : K)

theorem originalSixTripleFst_over :
    (originalSixTripleFstRing K a b d).comp (originalSixSurfacePair K a b) = originalSixTripleSurface K a b d := by
  unfold originalSixSurfacePair originalSixTripleSurface
  rw [← RingHom.comp_assoc, originalSixTripleFstRead]

theorem originalSixTripleSnd_over :
    (originalSixTripleSndRing K a b d).comp (originalSixSurfacePair K a d) = originalSixTripleSurface K a b d := by
  unfold originalSixSurfacePair originalSixTripleSurface
  rw [← RingHom.comp_assoc, originalSixTripleSndRead]

def originalSixArcTripleTensorLeft :
    firstArcTensor t (originalSixSurfacePair K a b) →+* firstArcTensor t (originalSixTripleSurface K a b d) :=
  originalChart_firstArcMap t (originalSixSurfacePair K a b) (originalSixTripleSurface K a b d)
    (originalSixTripleFstRing K a b d) (originalSixTripleFst_over K a b d)

def originalSixArcTripleTensorRight :
    firstArcTensor t (originalSixSurfacePair K a d) →+* firstArcTensor t (originalSixTripleSurface K a b d) :=
  originalChart_firstArcMap t (originalSixSurfacePair K a d) (originalSixTripleSurface K a b d)
    (originalSixTripleSndRing K a b d) (originalSixTripleSnd_over K a b d)

def originalSixArcTripleTensorRotate :
    firstArcTensor t (originalSixTripleSurface K b d a) →+* firstArcTensor t (originalSixTripleSurface K a b d) :=
  originalChart_firstArcMap t (originalSixTripleSurface K b d a) (originalSixTripleSurface K a b d)
    (originalSixTripleRotateRing K a b d) (originalSixTripleRotate_over_surface K a b d)

omit [CharZero K] in
private theorem firstMapSameUnderlying {X Y : Type u} [CommRing X] [CommRing Y]
    (q₁ : HROriginalWireBase.Surface K →+* X) (q₂ : HROriginalWireBase.Surface K →+* Y)
    (f g : X →+* Y) (hf : f.comp q₁ = q₂) (hg : g.comp q₁ = q₂) (h : f = g) :
    originalChart_firstArcMap t q₁ q₂ f hf = originalChart_firstArcMap t q₁ q₂ g hg := by
  subst g
  rfl

theorem originalSixArcTripleTensorLeft_reads :
    (originalSixArcTripleTensorLeft K a b d t).comp (originalSixArcPairFstMap K t a b) =
      HROriginalKMSixArcTripleTensor.originalSixArcTripleTensorMap K a b d t := by
  unfold originalSixArcTripleTensorLeft originalSixArcPairFstMap HROriginalKMSixArcTripleTensor.originalSixArcTripleTensorMap
  rw [firstArcMap_comp]
  exact firstMapSameUnderlying K t _ _ _ _ _ _ (originalSixTripleFstRead K a b d)

theorem originalSixArcTripleTensorRight_reads :
    (originalSixArcTripleTensorRight K a b d t).comp (originalSixArcPairFstMap K t a d) =
      HROriginalKMSixArcTripleTensor.originalSixArcTripleTensorMap K a b d t := by
  unfold originalSixArcTripleTensorRight originalSixArcPairFstMap HROriginalKMSixArcTripleTensor.originalSixArcTripleTensorMap
  rw [firstArcMap_comp]
  exact firstMapSameUnderlying K t _ _ _ _ _ _ (originalSixTripleSndRead K a b d)

theorem originalSixArcTripleTensorRotate_fac :
    (originalSixArcTripleTensorRotate K a b d t).comp (originalSixArcTripleTensorRight K b d a t) =
      (originalSixArcTripleTensorLeft K a b d t).comp (originalSixArcPairSwapMap K t a b) := by
  unfold originalSixArcTripleTensorRotate originalSixArcTripleTensorRight originalSixArcTripleTensorLeft originalSixArcPairSwapMap
  rw [firstArcMap_comp, firstArcMap_comp]
  exact firstMapSameUnderlying K t _ _ _ _ _ _ (originalSixTripleRotateRing_factors K a b d)

theorem originalSixArcTripleTensorRotate_cocycle :
    (originalSixArcTripleTensorRotate K a b d t).comp
        ((originalSixArcTripleTensorRotate K b d a t).comp (originalSixArcTripleTensorRotate K d a b t)) =
      RingHom.id _ := by
  unfold originalSixArcTripleTensorRotate
  rw [firstArcMap_comp, firstArcMap_comp, ← firstArcMap_id t (originalSixTripleSurface K a b d)]
  exact firstMapSameUnderlying K t _ _ _ _ _ _ (originalSixTripleRotateRing_cocycle K a b d)

#print axioms originalSixTripleFst_over
#print axioms originalSixTripleSnd_over
#print axioms originalSixArcTripleTensorLeft_reads
#print axioms originalSixArcTripleTensorRight_reads
#print axioms originalSixArcTripleTensorRotate_fac
#print axioms originalSixArcTripleTensorRotate_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcTripleMaps
