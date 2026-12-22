import HigherReconstruction.HHBarCharMatrixPath

/-! The signed degree-(q₁+q₂) product in the original reduced field
fibre: the pair j → l, i → j collapses to i → l. The sign here is the
sign of the suspended first input, not the outer Hochschild sign. -/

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

def originalPrismNativeSignedMiddleProduct31 (M : Omission T b)
    (q₁ q₂ : ℤ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    (M.reduced (time i t) (time l t)).X (q₁ + q₂) := by
  refine ⟨(koszulSign k (q₁ - 1) • a.val) * c.val, ?_⟩
  change (koszulSign k (q₁ - 1) • a.val) * c.val ∈ good k T (q₁ + q₂)
  have ha : koszulSign k (q₁ - 1) • a.val ∈ good k T q₁ :=
    (space k T q₁).smul_mem _ a.property
  exact good_mul ha c.property

theorem originalPrismNativeSignedMiddleProduct_encode31
    (M : Omission T b) (ad : Adapted T b) (q₁ q₂ : ℤ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    MatrixBar.encode (originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c) =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c) := by
  let a₀ : space k T q₁ := a
  let c₀ : space k T q₂ := c
  have hGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q₁ - 1)
      (MatrixBar.encode a₀) := by
    intro d hd
    change d.1 - 1 = q₁ - 1
    exact congrArg (fun q : ℤ => q - 1) (MatrixBar.homogeneous a₀ hd)
  have hSign :
      decode k T (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a₀)) =
        koszulSign k (q₁ - 1) • a₀.val := by
    rw [parityX_grade hGrade, map_smul, MatrixBar.read_encode]
  apply MatrixBar.injective (k := k) (T := T)
  change decode k T (MatrixBar.encode
      (originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c)) =
    decode k T (MatrixBar.product k T
      (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a₀)) (MatrixBar.encode c₀))
  calc
    _ = (koszulSign k (q₁ - 1) • a₀.val) * c₀.val := MatrixBar.read_encode _
    _ = _ := by rw [MatrixBar.decode_mul, hSign, MatrixBar.read_encode]

#print axioms originalPrismNativeSignedMiddleProduct31
#print axioms originalPrismNativeSignedMiddleProduct_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
