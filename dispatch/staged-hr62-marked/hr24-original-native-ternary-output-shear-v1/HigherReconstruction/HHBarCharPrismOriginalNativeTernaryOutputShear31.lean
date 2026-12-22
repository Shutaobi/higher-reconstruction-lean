import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCoeff31
import HigherReconstruction.HHBarCharPrismOriginalNativeFibreShear31

/-! The pure output shear on the same original ternary native
coefficient. It raises its native degree (p+q₁+q₂+q₃−2) by one,
in exactly Hom(i,m), and reads the same original encoded word.
It does not include the preceding coefficient or any input shear. -/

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

def originalPrismNativeTernaryOutputShear31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    ((deform ad hx hw).reduced (time i t) (time m t)).X ((p + q₁ + q₂ + q₃ - 2) + 1) :=
  originalPrismNativeFibreShear31 ad hx hw (p + q₁ + q₂ + q₃ - 2) i m t
    (originalPrismNativeTernaryCoeff31 (deform ad hx hw) ad p q₁ q₂ q₃ z r i j l m t a c e)

theorem originalPrismNativeTernaryOutputShear_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    MatrixBar.encode (originalPrismNativeTernaryOutputShear31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e) =
      (twistOdd ad hx hw).shear m i (DiagonalBar.Prism.ev (z.co r) m
        [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]) := by
  let M := deform ad hx hw
  let n := p + q₁ + q₂ + q₃ - 2
  let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  let W := twistOdd ad hx hw
  let v := DiagonalBar.Prism.ev (z.co r) m [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
  have hU : MatrixBar.encode U = v :=
    originalPrismNativeTernaryCoeff_encode31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  change MatrixBar.encode (originalPrismNativeFibreShear31 ad hx hw n i m t U) = W.shear m i v
  exact (originalPrismNativeFibreShear_encode31 ad hx hw n i m t U).trans
    (congrArg (W.shear m i) hU)

theorem originalPrismNativeTernaryOutputShear_grade31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (p + q₁ + q₂ + q₃ - 2)
      ((twistOdd ad hx hw).shear m i (DiagonalBar.Prism.ev (z.co r) m
        [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)])) := by
  rw [← originalPrismNativeTernaryOutputShear_encode31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e]
  intro y hy
  have h := MatrixBar.homogeneous
    (originalPrismNativeTernaryOutputShear31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e) hy
  change y.1 - 1 = p + q₁ + q₂ + q₃ - 2
  omega

theorem originalPrismNativeTernaryOutputShear_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    (originalPrismNativeTernaryOutputShear31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e).val =
      decode k T ((twistOdd ad hx hw).shear m i (DiagonalBar.Prism.ev (z.co r) m
        [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)])) := by
  let U := originalPrismNativeTernaryOutputShear31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  exact (MatrixBar.read_encode U).symm.trans
    (congrArg (decode k T)
      (originalPrismNativeTernaryOutputShear_encode31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e))

#print axioms originalPrismNativeTernaryOutputShear31
#print axioms originalPrismNativeTernaryOutputShear_encode31
#print axioms originalPrismNativeTernaryOutputShear_grade31
#print axioms originalPrismNativeTernaryOutputShear_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
