import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31
import HigherReconstruction.DiagonalSection31CFOriginalDoubledHarmonicProjection31

/-! The two actual directed labels of each original graph edge are read
in the all-subset ARRTW coordinates, not in the finer disjoint ratio
closure. Both the aerial and the real target use the frozen label
selectors; the only reversal is complex conjugation of the reflected
source direction, exactly as in the printed harmonic angle. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

def cf31ARRTWEdgePhase31 (G : Graph b n) (e : Slot b n)
    (w : (S : CF31ARRTWRetainedSubset31 b n) → CF31ARRTWEllipsoid (↥S.val)) : ℝ × ℝ :=
  let p := cf31DoublePhaseDirectPair G e
  let q := cf31DoublePhaseReflectedPair G e
  cf31PhaseMul (cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p)))
    (bar (cf31ARRTWPairDirection31 q (w (cf31ARRTWPairSubset31 q))))

theorem cf31ARRTWEdgePhase_openChart31 (G : Graph b n) (e : Slot b n)
    (U : CFConfPlus31 ℝ b n) :
    cf31ARRTWEdgePhase31 G e (cf31ARRTWOpenEllipsoid31 U) =
      cf31PrintedEdgePhase G (cfNormalizeAffine31 U).val e := by
  let p := cf31DoublePhaseDirectPair G e
  let q := cf31DoublePhaseReflectedPair G e
  have a : cf31ARRTWPairDirection31 p
      (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 p)) =
        cf31UnitPhase (cf31DoubleOpenGap U p) :=
    cf31ARRTWOpenPairDirection31 U p
  have b : cf31ARRTWPairDirection31 q
      (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 q)) =
        cf31UnitPhase (cf31DoubleOpenGap U q) :=
    cf31ARRTWOpenPairDirection31 U q
  calc
    cf31ARRTWEdgePhase31 G e (cf31ARRTWOpenEllipsoid31 U) =
        cf31DoubleHarmonicPhase G e (cf31DoubleOpenCoordinates U) := by
      change cf31PhaseMul
          (cf31ARRTWPairDirection31 p (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 p)))
          (bar (cf31ARRTWPairDirection31 q (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 q)))) =
        cf31PhaseMul (cf31UnitPhase (cf31DoubleOpenGap U p)) (bar (cf31UnitPhase (cf31DoubleOpenGap U q)))
      rw [a,b]
    _ = cf31ConfEdgePhase G e U := cf31DoubleHarmonicPhase_coordinateRead31 G e U
    _ = _ := cf31ConfEdgePhase_normalized G e U

#print axioms cf31ARRTWEdgePhase31
#print axioms cf31ARRTWEdgePhase_openChart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
