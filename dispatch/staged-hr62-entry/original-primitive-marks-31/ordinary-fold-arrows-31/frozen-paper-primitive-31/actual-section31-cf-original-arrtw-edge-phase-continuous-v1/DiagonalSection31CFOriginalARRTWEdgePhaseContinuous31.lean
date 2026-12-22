import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhase31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31

/-! The original harmonic edge on the all-subset product is continuous
for its actual induced topology. This is independent of smooth chart
installation. It only takes the same two fixed pair factors and their
first/second label evaluations. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWEllipsoid_evalContinuous31
    (S : CF31ARRTWRetainedSubset31 b n) (j : ↥S.val) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 b n => (w S).val j) := by
  have hv : Continuous (fun z : CF31ARRTWEllipsoid (↥S.val) => z.val) :=
    continuous_induced_dom
  exact (continuous_apply j).comp (hv.comp (continuous_apply S))

theorem cf31ARRTWPairDirection_productContinuous31 (p : CFDoubleOpenPair31 b n) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 b n =>
      cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p))) := by
  let S := cf31ARRTWPairSubset31 p
  have h := (cf31ARRTWEllipsoid_evalContinuous31 S (cf31ARRTWPairFirst31 p)).sub
    (cf31ARRTWEllipsoid_evalContinuous31 S (cf31ARRTWPairSecond31 p))
  exact (h.fst.div_const _).prodMk (h.snd.div_const _)

theorem cf31ARRTWEdgePhase_productContinuous31 (G : Graph b n) (e : Slot b n) :
    Continuous (cf31ARRTWEdgePhase31 G e) := by
  have a := cf31ARRTWPairDirection_productContinuous31 (cf31DoublePhaseDirectPair G e)
  have c := cf31ARRTWPairDirection_productContinuous31 (cf31DoublePhaseReflectedPair G e)
  exact ((a.fst.mul c.fst).sub (a.snd.mul c.snd.neg)).prodMk
    ((a.snd.mul c.fst).add (a.fst.mul c.snd.neg))

#print axioms cf31ARRTWPairDirection_productContinuous31
#print axioms cf31ARRTWEdgePhase_productContinuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
