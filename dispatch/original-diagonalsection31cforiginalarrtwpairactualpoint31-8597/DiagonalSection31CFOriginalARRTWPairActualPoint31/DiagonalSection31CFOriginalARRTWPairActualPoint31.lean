import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairPointRead31

/-! Evaluating a specified ordered label of the actual native pair
factor through the already verified inverse direction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWPairActualPoint31 (p : CFDoubleOpenPair31 b n)
    (U : CFConfPlus31 ℝ b n) (second : Bool) : ℝ × ℝ :=
  let w := cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 p)
  if second then w.val (cf31ARRTWPairSecond31 p) else w.val (cf31ARRTWPairFirst31 p)

theorem cf31ARRTWPairActualPoint_ofDirection31 (p : CFDoubleOpenPair31 b n)
    (U : CFConfPlus31 ℝ b n) (second : Bool) (a : ℝ × ℝ)
    (eq : cf31UnitPhase (cf31DoubleOpenGap U p) = a) :
    cf31ARRTWPairPointOfDirection31 second a = cf31ARRTWPairActualPoint31 p U second :=
  (congrArg (cf31ARRTWPairPointOfDirection31 second) eq.symm).trans
    (cf31ARRTWPairPointOfDirection_open31 U p second)

#print axioms cf31ARRTWPairActualPoint_ofDirection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
