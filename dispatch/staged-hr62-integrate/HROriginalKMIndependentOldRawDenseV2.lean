import HROriginalKMIndependentOldRawGlue

/-! The independent old raw atlas carries the same fixed original
dense graph. Both actual pair legs give the same affine readings;
this is a statement of morphisms, not just of points. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open W4Universal UniversalResidual HROriginalKMRawAllExactPullbacks
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance independentOldDenseSectionsRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

abbrev independentOldRawDenseSpec : Scheme.{u} := Spec (CommRingCat.of (OldVDenseU K))

def independentOldRawPairDense : (s t : Bool) → (f g : Fin 4 → Bool) →
    (independentOldRawDenseSpec K ⟶ originalPublishedRawPair K s t f g)
  | false, false, f, g => rawSamePairDense K false f (originalVFrameDiff f g)
  | true, true, f, g => rawSamePairDense K true f (originalVFrameDiff f g)
  | false, true, f, g => rawMixedPairDense K false f (originalVFrameDiff f g)
  | true, false, f, g => rawMixedPairDense K true f (originalVFrameDiff f g)

theorem independentOldRawPairDense_left (s t : Bool) (f g : Fin 4 → Bool) :
    independentOldRawPairDense K s t f g ≫ originalPublishedRawPair_left K s t f g =
      originalRawFrameDenseToClosure K s f := by
  cases s <;> cases t
  · exact rawSamePairDense_left K false f _
  · exact rawMixedPairDense_left K false f _
  · exact rawMixedPairDense_left K true f _
  · exact rawSamePairDense_left K true f _

theorem independentOldRawPairDense_right (s t : Bool) (f g : Fin 4 → Bool) :
    independentOldRawPairDense K s t f g ≫ originalPublishedRawPair_right K s t f g =
      originalRawFrameDenseToClosure K t g := by
  have h := HROriginalKMRawVVExactPullback.originalFrameDiff_reverse_subset f g
  cases s <;> cases t
  · exact rawSamePairDense_right K false f g _ h
  · exact rawMixedPairDense_right K false true f g _ h
  · exact rawMixedPairDense_right K true false f g _ h
  · exact rawSamePairDense_right K true f g _ h

theorem independentOldRawDense_frame_agreement (a b : OriginalPublishedFrameIndex) :
    originalRawFrameDenseToClosure K a.1 a.2 ≫ independentOldRawChartIncl K a =
      originalRawFrameDenseToClosure K b.1 b.2 ≫ independentOldRawChartIncl K b := by
  have h := (independentOldRawSchemePair K a b).w
  simpa only [← Category.assoc, independentOldRawPairDense_left, independentOldRawPairDense_right] using
    congrArg (fun z => independentOldRawPairDense K a.1 b.1 a.2 b.2 ≫ z) h

def independentOldRawBaseFrame : OriginalPublishedFrameIndex := (false, fun _ => false)

def independentOldRawDense : independentOldRawDenseSpec K ⟶ independentOldRawScheme K :=
  originalRawFrameDenseToClosure K independentOldRawBaseFrame.1 independentOldRawBaseFrame.2 ≫
    independentOldRawChartIncl K independentOldRawBaseFrame

theorem independentOldRawDense_reads (a : OriginalPublishedFrameIndex) :
    originalRawFrameDenseToClosure K a.1 a.2 ≫ independentOldRawChartIncl K a = independentOldRawDense K :=
  independentOldRawDense_frame_agreement K a independentOldRawBaseFrame

#print axioms independentOldRawPairDense_left
#print axioms independentOldRawPairDense_right
#print axioms independentOldRawDense_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
