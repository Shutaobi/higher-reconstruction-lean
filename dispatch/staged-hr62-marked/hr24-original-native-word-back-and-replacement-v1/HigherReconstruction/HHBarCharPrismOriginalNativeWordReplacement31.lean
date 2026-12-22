import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! The actual single replacement term of the original inside row.
After the earlier letters have passed through parityX, the indicated
native arrow is replaced by its genuine differential at the same t. -/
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


theorem originalPrismNativeWordReplacement_signedRead31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p d : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j : Bool) (t : k)
    (pre post : DiagonalBar.Prism.Path k (Index k T))
    (a : ((deform ad hx hw).reduced (time j t) (time (DiagonalBar.Prism.stop i pre) t)).X d) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let m := DiagonalBar.Prism.stop i pre
    let C := M.reduced (time j t) (time m t)
    let pre' := originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) pre
    DiagonalBar.Prism.stop i pre' = m ∧
      -DiagonalBar.Prism.ev (z.co r) i (pre' ++ ((MatrixBar.encode (C.d d a), j) :: post)) =
        -DiagonalBar.Prism.ev (z.co r) i (pre' ++ (((source ad).d (MatrixBar.encode a), j) :: post)) +
        t • (-DiagonalBar.Prism.ev (z.co r) i (pre' ++ ((W.shear m j (MatrixBar.encode a), j) :: post))) := by
  intro M W m C pre'
  constructor
  · exact originalPrismWordSignedPrefix_stop31 (MatrixBar.g (k := k) (T := T)) i pre
  · let a₀ := MatrixBar.encode a
    let E := originalPrismWordSlotLinear31 (z.co r) i j pre' post
    have hD : MatrixBar.encode (C.d d a) = (source ad).d a₀ + t • W.shear m j a₀ :=
      originalPrismSingletonNativeInput_encodeD31 ad hx hw d j m t a
    have hE : E (MatrixBar.encode (C.d d a)) =
        E ((source ad).d a₀) + t • E (W.shear m j a₀) := by
      simpa only [map_add, map_smul] using congrArg (fun u => E u) hD
    change -E (MatrixBar.encode (C.d d a)) = -E ((source ad).d a₀) + t • (-E (W.shear m j a₀))
    rw [hE, smul_neg]
    abel

#print axioms originalPrismNativeWordReplacement_signedRead31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
