import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPathOperations31
import HigherReconstruction.HHBarCharPrismOriginalNativeFixedCutArrow31

/-! The actual fixed-cut inverse supplies exactly one native letter.
No native witness is manufactured from the degree of a whole tensor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


theorem originalPrismNativeTypedPath_insertFixedCut31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q d : ℤ) (i j s : Bool) (t : k)
    (pre post : DiagonalBar.Prism.Path k (Index k T))
    (hPre : OriginalPrismNativeTypedPath31 (deform ad hx hw) t s
      (DiagonalBar.Prism.stop s pre) p pre)
    (hPost : OriginalPrismNativeTypedPath31 (deform ad hx hw) t j i q post)
    (v : MatrixBar.L k T) (hV : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1) v) :
    OriginalPrismNativeTypedPath31 (deform ad hx hw) t s i
      (p + ((d - 1) + q)) (pre ++ ((v, j) :: post)) := by
  let M := deform ad hx hw
  let m := DiagonalBar.Prism.stop s pre
  let a : (M.reduced (time j t) (time m t)).X d :=
    originalPrismNativeFixedCutArrow31 ad hx hw d s j t pre v hV
  have hA : MatrixBar.encode a = v :=
    originalPrismNativeFixedCutArrow_encode31 ad hx hw d s j t pre v hV
  have hTail := OriginalPrismNativeTypedPath31.cons i j m q post d a hPost
  rw [hA] at hTail
  exact originalPrismNativeTypedPath_append31 M t hPre hTail

#print axioms originalPrismNativeTypedPath_insertFixedCut31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
