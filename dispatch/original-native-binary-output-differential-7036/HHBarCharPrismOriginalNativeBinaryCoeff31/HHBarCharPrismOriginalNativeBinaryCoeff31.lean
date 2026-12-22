import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! Serialize the actual arity-two coefficient of the given original z
on two homogeneous native inputs. The output has unsuspended degree
p+q₁+q₂−1 in the original source-to-target Hom. -/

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

def originalPrismNativeBinaryCoeff31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    (M.reduced (time i t) (time l t)).X (p + q₁ + q₂ - 1) := by
  let g₀ := MatrixBar.g (k := k) (T := T)
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, j), (c₀, i)]
  have ha : BarTriangular.letter a₀ ∈ Homogeneous k g₀ (q₁ - 1) := by
    apply BarTriangular.letter_grade
    intro y hy
    change y.1 - 1 = q₁ - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)
  have hc : BarTriangular.letter c₀ ∈ Homogeneous k g₀ (q₂ - 1) := by
    apply BarTriangular.letter_grade
    intro y hy
    change y.1 - 1 = q₂ - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous c hy)
  have hTensor : DiagonalBar.Prism.tensor w =
      BarTriangular.letter a₀ * BarTriangular.letter c₀ := by
    change BarTriangular.letter a₀ *
        (BarTriangular.letter c₀ * (1 : DiagonalBar.V k (Index k T))) = _
    rw [mul_one]
  have hWord : DiagonalBar.Prism.tensor w ∈ Homogeneous k g₀ ((q₁ - 1) + (q₂ - 1)) :=
    hTensor.symm ▸ BarTriangular.grade_mul ha hc
  have hGr : DiagonalBar.Grade g₀ (((q₁ - 1) + (q₂ - 1)) + p)
      (DiagonalBar.Prism.ev (z.co r) l w) := z.grade r l (labels w) hWord
  refine ⟨decode k T (DiagonalBar.Prism.ev (z.co r) l w), ?_⟩
  change decode k T (DiagonalBar.Prism.ev (z.co r) l w) ∈ good k T (p + q₁ + q₂ - 1)
  apply MatrixBar.decode_degree
  intro y hy
  have e := hGr y hy
  change y.1 - 1 = (q₁ - 1) + (q₂ - 1) + p at e
  omega

theorem originalPrismNativeBinaryCoeff_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    (originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c).val =
      decode k T (DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]) := rfl

theorem originalPrismNativeBinaryCoeff_encode31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    MatrixBar.encode (originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c) =
      DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode a, j), (MatrixBar.encode c, i)] := by
  apply MatrixBar.injective (k := k) (T := T)
  exact (MatrixBar.read_encode _).trans (originalPrismNativeBinaryCoeff_value31 M ad p q₁ q₂ z r i j l t a c)

#print axioms originalPrismNativeBinaryCoeff31
#print axioms originalPrismNativeBinaryCoeff_value31
#print axioms originalPrismNativeBinaryCoeff_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
