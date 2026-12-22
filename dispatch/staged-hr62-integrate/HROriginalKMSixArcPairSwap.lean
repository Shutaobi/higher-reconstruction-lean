import HROriginalKMSixPairSwapRing
import HROriginalKMSixArcPairPrincipal
import HROriginalKMOriginalArcChartFunctorLaws

/-! The marked pair ordering involution and second projection after
the actual Cartan arc. The rings are the ones already specified by the
original six-chart pullbacks, not a new family of overlaps. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcPairSwap

open CategoryTheory
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctorLaws
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (a b : Option (Fin 5))

theorem originalSixPairSwapRing_over (a b : Option (Fin 5)) :
    (originalSixPairSwapRing K a b).hom.comp (originalSixSurfacePair K b a) = originalSixSurfacePair K a b :=
  congrArg (fun v => v.hom) (originalSixPairSwapRing_over_surface K a b)

def originalSixArcPairSndMap :
    firstArcTensor c (originalSixSurfaceWhole K b) →+* firstArcTensor c (originalSixSurfacePair K a b) :=
  originalChart_firstArcMap c (originalSixSurfaceWhole K b) (originalSixSurfacePair K a b)
    (originalSixPairSndRing K a b).hom (originalSixSurfacePair_snd K a b)

def originalSixArcPairSwapMap :
    firstArcTensor c (originalSixSurfacePair K b a) →+* firstArcTensor c (originalSixSurfacePair K a b) :=
  originalChart_firstArcMap c (originalSixSurfacePair K b a) (originalSixSurfacePair K a b)
    (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b)

private theorem arcMapSameUnderlying {K₀ : Type u} [Field K₀] (c₀ : K₀)
    {X Y : Type u} [CommRing X] [CommRing Y]
    (x : HROriginalWireBase.Surface K₀ →+* X) (y : HROriginalWireBase.Surface K₀ →+* Y)
    (u v : X →+* Y) (hu : u.comp x = y) (hv : v.comp x = y) (h : u = v) :
    originalChart_firstArcMap c₀ x y u hu = originalChart_firstArcMap c₀ x y v hv := by
  subst v
  rfl

theorem originalSixArcPairSwapMap_reads :
    (originalSixArcPairSwapMap K c a b).comp (originalSixArcPairFstMap K c b a) =
      originalSixArcPairSndMap K c a b := by
  unfold originalSixArcPairSwapMap originalSixArcPairFstMap originalSixArcPairSndMap
  rw [firstArcMap_comp]
  exact arcMapSameUnderlying _ _ _ _ _ _ _
    (congrArg (fun v => v.hom) (originalSixPairSwapRing_reads_snd K a b))

theorem originalSixArcPairSwapMap_inv :
    (originalSixArcPairSwapMap K c b a).comp (originalSixArcPairSwapMap K c a b) = RingHom.id _ := by
  unfold originalSixArcPairSwapMap
  rw [firstArcMap_comp, ← firstArcMap_id c (originalSixSurfacePair K b a)]
  exact arcMapSameUnderlying _ _ _ _ _ _ _
    (congrArg (fun v => v.hom) (originalSixPairSwapRing_involution K a b))

def originalSixArcPairSwapEquiv :
    firstArcTensor c (originalSixSurfacePair K b a) ≃+* firstArcTensor c (originalSixSurfacePair K a b) :=
  RingEquiv.ofRingHom (originalSixArcPairSwapMap K c a b) (originalSixArcPairSwapMap K c b a)
    (originalSixArcPairSwapMap_inv K c b a) (originalSixArcPairSwapMap_inv K c a b)

theorem originalSixArcPairSwapMap_natural :
    (originalSixArcPairSwapMap K c a b).comp (chartToFirstArcTensor c (originalSixSurfacePair K b a)) =
      (chartToFirstArcTensor c (originalSixSurfacePair K a b)).comp (originalSixPairSwapRing K a b).hom :=
  RingHom.ext (originalChart_firstArcMap_reads_chart c (originalSixSurfacePair K b a) (originalSixSurfacePair K a b)
    (originalSixPairSwapRing K a b).hom (originalSixPairSwapRing_over K a b))

#print axioms originalSixPairSwapRing_over
#print axioms originalSixArcPairSwapMap_reads
#print axioms originalSixArcPairSwapMap_inv
#print axioms originalSixArcPairSwapMap_natural

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcPairSwap
