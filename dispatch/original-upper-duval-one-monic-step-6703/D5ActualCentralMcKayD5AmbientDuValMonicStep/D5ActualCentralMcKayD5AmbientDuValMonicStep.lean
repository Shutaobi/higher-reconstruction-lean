import D5ActualCentralMcKayD5AmbientAxisCoefficientSplit
import HROriginalKMActualD5CentralDuValRing

/-! One monic reduction step on the actual original Du Val equation.
The linear-in-x piece and twice-shifted original series come from the
checked native coordinate split, not a chosen formal-ring substitute. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "Xx" => (MvPowerSeries.X Chart.Axis.x : Chart.Ring3 K)
local notation "cutX" => originalD5AmbientAxisZeroRead K Chart.Axis.x
local notation "shiftX" => originalD5AmbientAxisShift K Chart.Axis.x

def originalD5AmbientXLinearPart (f : P) : P :=
  cutX f + Xx * cutX (shiftX f)

def originalD5AmbientXShiftTwo (f : P) : P := shiftX (shiftX f)

theorem originalD5AmbientXTwoSplit (f : P) :
    f = originalD5AmbientXLinearPart K f + Xx ^ 2 * originalD5AmbientXShiftTwo K f := by
  calc
    f = Xx * shiftX f + cutX f := originalD5AmbientAxisSplit K Chart.Axis.x f
    _ = Xx * (Xx * shiftX (shiftX f) + cutX (shiftX f)) + cutX f :=
      congrArg (fun a : P => Xx * a + cutX f) (originalD5AmbientAxisSplit K Chart.Axis.x (shiftX f))
    _ = _ := by
      simp only [originalD5AmbientXLinearPart, originalD5AmbientXShiftTwo]
      ring

def originalD5AmbientDuValUZPart : P :=
  (MvPowerSeries.X Chart.Axis.u : P) * (MvPowerSeries.X Chart.Axis.z : P) ^ 2 +
    (MvPowerSeries.X Chart.Axis.u : P) ^ 4

def originalD5AmbientDuValMonicStep (f : P) : P :=
  -(originalD5AmbientDuValUZPart K * originalD5AmbientXShiftTwo K f)

theorem originalD5AmbientDuValMonicStep_equation (f : P) :
    f = originalD5AmbientXLinearPart K f +
      originalD5DuValEquation K * originalD5AmbientXShiftTwo K f +
      originalD5AmbientDuValMonicStep K f := by
  calc
    f = originalD5AmbientXLinearPart K f + Xx ^ 2 * originalD5AmbientXShiftTwo K f :=
      originalD5AmbientXTwoSplit K f
    _ = _ := by
      simp only [originalD5DuValEquation, originalD5AmbientDuValMonicStep, originalD5AmbientDuValUZPart]
      ring

#print axioms originalD5AmbientXTwoSplit
#print axioms originalD5AmbientDuValMonicStep_equation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
