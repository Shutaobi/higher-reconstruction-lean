import HigherReconstruction.DiagonalSection31CFOriginalARRTWS1FactorLabels31
import HigherReconstruction.DiagonalSection31CFOriginalA5S1MagnifiedGapResidual31

/-! At the actual strictly inward S₁ collar, use the same two native
air coordinates to compute the two retained directions. The source
of the reflected gap is conjugated; the target is not. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWS1_directDirection_read31
    (z : CFAerialPairCollarParameters31 b n) (U : CFConfPlus31 ℝ (b+1) n)
    (hρ : 0 < z.2.1)
    (h₀ : U.air 0 = aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) 0)
    (h₁ : U.air (cf31A5S1PairMoving b) =
      aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) (cf31A5S1PairMoving b))
    (hd : 0 < radius (cf31A5S1DirectResidual31 z)) :
    cf31UnitPhase (cf31DoubleOpenGap U (cf31ARRTWS1DirectPair31 b n)) =
      cf31UnitPhase (cf31A5S1DirectResidual31 z) := by
  have e : cf31DoubleOpenGap U (cf31ARRTWS1DirectPair31 b n) =
      z.2.1 • cf31A5S1DirectResidual31 z := by
    change U.air 0 - U.air (cf31A5S1PairMoving b) = _
    rw [h₀,h₁]
    exact (cf31A5S1Pair_aerialGaps31 z).1
  exact (congrArg cf31UnitPhase e).trans
    (cf31UnitPhase_pos_smul z.2.1 hρ _ hd)

theorem cf31ARRTWS1_reflectedDirection_read31
    (z : CFAerialPairCollarParameters31 b n) (U : CFConfPlus31 ℝ (b+1) n)
    (h₀ : U.air 0 = aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) 0)
    (h₁ : U.air (cf31A5S1PairMoving b) =
      aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) (cf31A5S1PairMoving b)) :
    cf31UnitPhase (cf31DoubleOpenGap U (cf31ARRTWS1ReflectedPair31 b n)) =
      cf31UnitPhase (cf31A5S1ReflectedResidual31 z) := by
  have e : cf31DoubleOpenGap U (cf31ARRTWS1ReflectedPair31 b n) =
      cf31A5S1ReflectedResidual31 z := by
    change bar (U.air 0) - U.air (cf31A5S1PairMoving b) = _
    rw [h₀,h₁]
    exact (cf31A5S1Pair_aerialGaps31 z).2.trans (one_smul ℝ _)
  exact congrArg cf31UnitPhase e

#print axioms cf31ARRTWS1_directDirection_read31
#print axioms cf31ARRTWS1_reflectedDirection_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
