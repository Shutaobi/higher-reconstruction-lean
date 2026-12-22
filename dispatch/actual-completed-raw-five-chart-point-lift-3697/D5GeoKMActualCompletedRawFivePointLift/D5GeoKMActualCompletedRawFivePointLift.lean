import D5GeoKMOriginalAffineClosedPoint
import HROriginalKMPublishedCompletedRawFiveGenerators

/-! On each actual one of the independent original 32 completed chart
rings, a compatible ambient point over an injectively included test
ring extends the generic point uniquely.  Compatibility is checked on
the complete base and the five original marked coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalRawAmbientFiveFlip
open HigherReconstruction.D5Contact.HROriginalAffineClosedPoint

universe u v w
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

local instance valuationPointWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance valuationPointDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance valuationPointCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

variable {V : Type v} {F : Type w} [CommRing V] [CommRing F]

theorem actualCompletedRawFivePoint_existsUnique (a : OriginalPublishedFrameIndex)
    (ι : V →+* F) (inj : Function.Injective ι)
    (base : Local.BaseRing c →+* V) (z : Option (Fin 4) → V)
    (generic : originalCompletedFiveChartRing K c i hi a →+* F)
    (hbase : ∀ t, generic (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi t) =
      ι (base t))
    (hslot : ∀ j, generic (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K a) i hi
      (rawOriginalQuotientRead K a (ambientMarkedSlot K j))) = ι (z j)) :
    ∃! f : originalCompletedFiveChartRing K c i hi a →+* V,
      f.comp (rawOriginalCompletedFiveRead K c i hi a) = MvPolynomial.eval₂Hom base z ∧
        ι.comp f = generic := by
  apply affineClosedPoint_existsUnique (rawOriginalCompletedFiveRead K c i hi a)
    (rawOriginalCompletedFiveRead_surj K c i hi a) ι inj (MvPolynomial.eval₂Hom base z) generic
  apply MvPolynomial.ringHom_ext
  · intro t
    change ι (MvPolynomial.eval₂Hom base z (MvPolynomial.C t)) =
      generic (rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.C t))
    rw [MvPolynomial.eval₂Hom_C, rawOriginalCompletedFiveRead_C]
    exact (hbase t).symm
  · intro j
    change ι (MvPolynomial.eval₂Hom base z (MvPolynomial.X j)) =
      generic (rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.X j))
    rw [MvPolynomial.eval₂Hom_X', rawOriginalCompletedFiveRead_X]
    exact (hslot j).symm

#print axioms actualCompletedRawFivePoint_existsUnique
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
