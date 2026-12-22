import HROriginalKMSixArcPairSwap
import HROriginalKMSixCompletedPairPrincipal

/-! The same pair-order involution under the actual completion of
the affine contraction: exact maps over the previously fixed arc. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairSwap

open CategoryTheory
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HROriginalKMSixArcPairSwap HROriginalKMSixCompletedPairPrincipal
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctorLaws
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (a b : Option (Fin 5)) (i : K) (hi : i ^ 2 = -1)

def originalSixCompletedPairSndMap :
    secondCompletedArcTensor c (originalSixSurfaceWhole K b) i hi →+*
      secondCompletedArcTensor c (originalSixSurfacePair K a b) i hi :=
  originalChart_secondArcMap c (originalSixSurfaceWhole K b) (originalSixSurfacePair K a b)
    (originalSixPairSndRing K a b).hom (originalSixSurfacePair_snd K a b) i hi

def originalSixCompletedPairSwapMap :
    secondCompletedArcTensor c (originalSixSurfacePair K b a) i hi →+*
      secondCompletedArcTensor c (originalSixSurfacePair K a b) i hi :=
  originalChart_secondArcMap c (originalSixSurfacePair K b a) (originalSixSurfacePair K a b)
    (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b) i hi

private theorem completedMapSameUnderlying {K₀ : Type u} [Field K₀] [CharZero K₀]
    (c₀ i₀ : K₀) (hi₀ : i₀ ^ 2 = -1)
    {X Y : Type u} [CommRing X] [CommRing Y]
    (x : HROriginalWireBase.Surface K₀ →+* X) (y : HROriginalWireBase.Surface K₀ →+* Y)
    (u v : X →+* Y) (hu : u.comp x = y) (hv : v.comp x = y) (h : u = v) :
    originalChart_secondArcMap c₀ x y u hu i₀ hi₀ = originalChart_secondArcMap c₀ x y v hv i₀ hi₀ := by
  subst v
  rfl

theorem originalSixCompletedPairSwapMap_reads :
    (originalSixCompletedPairSwapMap K c a b i hi).comp (originalSixCompletedPairFstMap K c b a i hi) =
      originalSixCompletedPairSndMap K c a b i hi := by
  unfold originalSixCompletedPairSwapMap originalSixCompletedPairFstMap originalSixCompletedPairSndMap
  rw [secondArcMap_comp]
  exact completedMapSameUnderlying _ _ _ _ _ _ _ _ _
    (congrArg (fun v => v.hom) (originalSixPairSwapRing_reads_snd K a b))

theorem originalSixCompletedPairSwapMap_inv :
    (originalSixCompletedPairSwapMap K c b a i hi).comp (originalSixCompletedPairSwapMap K c a b i hi) =
      RingHom.id _ := by
  unfold originalSixCompletedPairSwapMap
  rw [secondArcMap_comp, ← secondArcMap_id c (originalSixSurfacePair K b a) i hi]
  exact completedMapSameUnderlying _ _ _ _ _ _ _ _ _
    (congrArg (fun v => v.hom) (originalSixPairSwapRing_involution K a b))

def originalSixCompletedPairSwapEquiv :
    secondCompletedArcTensor c (originalSixSurfacePair K b a) i hi ≃+*
      secondCompletedArcTensor c (originalSixSurfacePair K a b) i hi :=
  RingEquiv.ofRingHom (originalSixCompletedPairSwapMap K c a b i hi) (originalSixCompletedPairSwapMap K c b a i hi)
    (originalSixCompletedPairSwapMap_inv K c b a i hi) (originalSixCompletedPairSwapMap_inv K c a b i hi)

theorem originalSixCompletedPairSwapMap_natural :
    (originalSixCompletedPairSwapMap K c a b i hi).comp
        (firstArcToSecondArcTensor c (originalSixSurfacePair K b a) i hi) =
      (firstArcToSecondArcTensor c (originalSixSurfacePair K a b) i hi).comp (originalSixArcPairSwapMap K c a b) :=
  RingHom.ext (originalChart_secondArcMap_reads_first_chart c (originalSixSurfacePair K b a)
    (originalSixSurfacePair K a b) (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b) i hi)

#print axioms originalSixCompletedPairSwapMap_reads
#print axioms originalSixCompletedPairSwapMap_inv
#print axioms originalSixCompletedPairSwapMap_natural

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairSwap
