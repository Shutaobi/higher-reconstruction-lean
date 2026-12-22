import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCoeff31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! Read the actual native output differential on one original ternary
coefficient at the same field t, on the original Hom i→m. The output
shear is exactly W.shear m i of the same target-first encoded word.
No input replacement or previous coefficient is used. -/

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

theorem originalPrismNativeTernaryOutputD_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    let v := DiagonalBar.Prism.ev (z.co r) m [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    MatrixBar.encode (C.d n U) = (source ad).d v + t • (twistOdd ad hx hw).shear m i v := by
  intro M C n U v
  have hU : MatrixBar.encode U = v :=
    originalPrismNativeTernaryCoeff_encode31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  have hD : MatrixBar.encode (C.d n U) =
      (source ad).d (MatrixBar.encode U) + t • (twistOdd ad hx hw).shear m i (MatrixBar.encode U) :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw n i m t U
  rw [hU] at hD
  exact hD

theorem originalPrismNativeTernaryOutputD_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    let v := DiagonalBar.Prism.ev (z.co r) m [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    (C.d n U).val = decode k T ((source ad).d v + t • (twistOdd ad hx hw).shear m i v) := by
  intro M C n U v
  have hD : MatrixBar.encode (C.d n U) =
      (source ad).d v + t • (twistOdd ad hx hw).shear m i v :=
    originalPrismNativeTernaryOutputD_encode31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  exact (MatrixBar.read_encode (C.d n U)).symm.trans (congrArg (decode k T) hD)

#print axioms originalPrismNativeTernaryOutputD_encode31
#print axioms originalPrismNativeTernaryOutputD_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
