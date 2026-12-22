import HROriginalKMSixCompletedTripleTensor
import HROriginalKMSixCompletedPairSwap
import HROriginalKMSixArcTripleMaps

/-! The actual adic functor on the two maps and the cyclic transition of
the same original triples. All composition laws come from the checked
completed contraction pushouts. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedTripleMaps

open CategoryTheory
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalKMSixProductTriples HROriginalKMSixOldTripleRotate HROriginalKMSixOldTripleCocycle HROriginalKMSixPairSwapRing
open HROriginalKMSixArcTripleMaps HROriginalKMSixCompletedTripleTensor
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartFunctorLaws
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t i : K) (hi : i ^ 2 = -1)

def originalSixCompletedTripleTensorLeft :
    secondCompletedArcTensor t (originalSixSurfacePair K a b) i hi →+*
      secondCompletedArcTensor t (originalSixTripleSurface K a b d) i hi :=
  originalChart_secondArcMap t (originalSixSurfacePair K a b) (originalSixTripleSurface K a b d)
    (originalSixTripleFstRing K a b d) (originalSixTripleFst_over K a b d) i hi

def originalSixCompletedTripleTensorRight :
    secondCompletedArcTensor t (originalSixSurfacePair K a d) i hi →+*
      secondCompletedArcTensor t (originalSixTripleSurface K a b d) i hi :=
  originalChart_secondArcMap t (originalSixSurfacePair K a d) (originalSixTripleSurface K a b d)
    (originalSixTripleSndRing K a b d) (originalSixTripleSnd_over K a b d) i hi

def originalSixCompletedTripleTensorRotate :
    secondCompletedArcTensor t (originalSixTripleSurface K b d a) i hi →+*
      secondCompletedArcTensor t (originalSixTripleSurface K a b d) i hi :=
  originalChart_secondArcMap t (originalSixTripleSurface K b d a) (originalSixTripleSurface K a b d)
    (originalSixTripleRotateRing K a b d) (originalSixTripleRotate_over_surface K a b d) i hi

private theorem secondMapSameUnderlying {X Y : Type u} [CommRing X] [CommRing Y]
    (q₁ : HROriginalWireBase.Surface K →+* X) (q₂ : HROriginalWireBase.Surface K →+* Y)
    (f g : X →+* Y) (hf : f.comp q₁ = q₂) (hg : g.comp q₁ = q₂) (h : f = g) :
    originalChart_secondArcMap t q₁ q₂ f hf i hi = originalChart_secondArcMap t q₁ q₂ g hg i hi := by
  subst g
  rfl

theorem originalSixCompletedTripleTensorLeft_reads :
    (originalSixCompletedTripleTensorLeft K a b d t i hi).comp (originalSixCompletedPairFstMap K t a b i hi) =
      originalSixCompletedTripleTensorMap K a b d t i hi := by
  unfold originalSixCompletedTripleTensorLeft originalSixCompletedPairFstMap originalSixCompletedTripleTensorMap
  rw [secondArcMap_comp]
  exact secondMapSameUnderlying K t i hi _ _ _ _ _ _ (originalSixTripleFstRead K a b d)

theorem originalSixCompletedTripleTensorRight_reads :
    (originalSixCompletedTripleTensorRight K a b d t i hi).comp (originalSixCompletedPairFstMap K t a d i hi) =
      originalSixCompletedTripleTensorMap K a b d t i hi := by
  unfold originalSixCompletedTripleTensorRight originalSixCompletedPairFstMap originalSixCompletedTripleTensorMap
  rw [secondArcMap_comp]
  exact secondMapSameUnderlying K t i hi _ _ _ _ _ _ (originalSixTripleSndRead K a b d)

theorem originalSixCompletedTripleTensorRotate_fac :
    (originalSixCompletedTripleTensorRotate K a b d t i hi).comp (originalSixCompletedTripleTensorRight K b d a t i hi) =
      (originalSixCompletedTripleTensorLeft K a b d t i hi).comp (originalSixCompletedPairSwapMap K t a b i hi) := by
  unfold originalSixCompletedTripleTensorRotate originalSixCompletedTripleTensorRight originalSixCompletedTripleTensorLeft
    originalSixCompletedPairSwapMap
  rw [secondArcMap_comp, secondArcMap_comp]
  exact secondMapSameUnderlying K t i hi _ _ _ _ _ _ (originalSixTripleRotateRing_factors K a b d)

theorem originalSixCompletedTripleTensorRotate_cocycle :
    (originalSixCompletedTripleTensorRotate K a b d t i hi).comp
        ((originalSixCompletedTripleTensorRotate K b d a t i hi).comp
          (originalSixCompletedTripleTensorRotate K d a b t i hi)) = RingHom.id _ := by
  unfold originalSixCompletedTripleTensorRotate
  rw [secondArcMap_comp, secondArcMap_comp, ← secondArcMap_id t (originalSixTripleSurface K a b d) i hi]
  exact secondMapSameUnderlying K t i hi _ _ _ _ _ _ (originalSixTripleRotateRing_cocycle K a b d)

#print axioms originalSixCompletedTripleTensorLeft_reads
#print axioms originalSixCompletedTripleTensorRight_reads
#print axioms originalSixCompletedTripleTensorRotate_fac
#print axioms originalSixCompletedTripleTensorRotate_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedTripleMaps
