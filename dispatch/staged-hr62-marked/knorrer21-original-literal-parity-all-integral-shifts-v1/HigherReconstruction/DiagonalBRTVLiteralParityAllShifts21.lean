import HigherReconstruction.DiagonalBRTVLiteralParityEvenShift21
import HigherReconstruction.DiagonalBRTVLiteralParityOddShift21

/-! Every integral cohomological shift of an original literal
label is witnessed on the exact same table: the label itself
at even degrees and its actual signed suspension at odd
degrees. This does not compare different Cokers or supports. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) (f : A)
private abbrev literalAllOriginalShiftTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalAllOriginalShiftTable21 φ f
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem literalOriginalAllIntegralShifts21 : (L₀).Shifts := by
  intro X n
  cases X with
  | up Q =>
    have h : n%2=0 ∨ n%2=1 := by omega
    rcases h with he|ho
    · exact ⟨(ULift.up Q : Label f),literalSameLabelEvenShift21 φ (ULift.up Q : Label f) n he⟩
    · exact ⟨(ULift.up (Factor.literalSuspendFactor31 Q) : Label f),
        literalSameSignedSuspensionOddShift21 φ Q n ho⟩

#print axioms literalOriginalAllIntegralShifts21
end HigherReconstruction.PointRecovery.Morita.Z2
end
