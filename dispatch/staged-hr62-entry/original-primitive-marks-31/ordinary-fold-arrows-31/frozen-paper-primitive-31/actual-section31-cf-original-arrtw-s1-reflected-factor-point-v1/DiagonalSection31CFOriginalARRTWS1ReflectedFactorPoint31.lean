import HigherReconstruction.DiagonalSection31CFOriginalARRTWS1FactorDirections31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairActualPoint31

/-! Read the actual two ARRTW factor evaluations of the direct and
reflected S₁ pairs. The reader only transports the already checked
exact direction in its own factor; there is no dependent rewrite
through the whole product and no case split on the pair. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWS1_reflectedFactorPoint_open31 (second : Bool)
    (z : CFAerialPairCollarParameters31 b n) (U : CFConfPlus31 ℝ (b+1) n)
    (h₀ : U.air 0 = aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) 0)
    (h₁ : U.air (cf31A5S1PairMoving b) =
      aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) (cf31A5S1PairMoving b)) :
    cf31ARRTWPairPointOfDirection31 second (cf31UnitPhase (cf31A5S1ReflectedResidual31 z)) =
      cf31ARRTWPairActualPoint31 (cf31ARRTWS1ReflectedPair31 b n) U second :=
  cf31ARRTWPairActualPoint_ofDirection31 (cf31ARRTWS1ReflectedPair31 b n) U second _
    (cf31ARRTWS1_reflectedDirection_read31 z U h₀ h₁)

#print axioms cf31ARRTWS1_reflectedFactorPoint_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
