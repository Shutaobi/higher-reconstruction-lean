import HigherReconstruction.HHBarCharPrismOriginalNativeTypedFaceSum31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! Apply the verified native field differential to the actual sum in
its same graded fibre, without comparing any individual wrong fibre
or discarding the original shear term. -/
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


theorem originalPrismNativeTypedFaceSum_encodeD31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j : Bool) (t : k) (rows : List (k × DiagonalBar.Prism.Path k (Index k T)))
    (hRows : ∀ u ∈ rows, OriginalPrismNativeTypedPath31 (deform ad hx hw) t i j q u.2) :
    let M := deform ad hx hw
    let C := M.reduced (time j t) (time i t)
    let n := q + p + 1
    let U := originalPrismNativeTypedFaceSum31 M ad p q z r i j t rows hRows
    let S := originalPrismRawWeightedFaceSum31 (z.co r) i rows
    MatrixBar.encode (C.d n U) = (source ad).d S + t • (twistOdd ad hx hw).shear i j S := by
  intro M C n U S
  have hU : MatrixBar.encode U = S :=
    originalPrismNativeTypedFaceSum_encode31 M ad p q z r i j t rows hRows
  have hD : MatrixBar.encode (C.d n U) =
      (source ad).d (MatrixBar.encode U) + t • (twistOdd ad hx hw).shear i j (MatrixBar.encode U) :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw n j i t U
  rw [hU] at hD
  exact hD

#print axioms originalPrismNativeTypedFaceSum_encodeD31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
