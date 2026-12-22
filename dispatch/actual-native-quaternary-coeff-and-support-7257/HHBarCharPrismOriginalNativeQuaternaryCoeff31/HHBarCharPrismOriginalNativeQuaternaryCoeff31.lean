import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! The original four-arrow word i → j → l → m → s, stored
target-first, reads the given same Relative coefficient in the
native Hom from i to s of degree p+q₁+q₂+q₃+q₄−3. -/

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

def originalPrismNativeQuaternaryCoeff31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    (M.reduced (time i t) (time s t)).X (p + q₁ + q₂ + q₃ + q₄ - 3) := by
  let g₀ := MatrixBar.g (k := k) (T := T)
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let h₀ := MatrixBar.encode h
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, m), (c₀, l), (e₀, j), (h₀, i)]
  have hLetter (q : ℤ) (v : space k T q) :
      BarTriangular.letter (MatrixBar.encode v) ∈ Homogeneous k g₀ (q - 1) := by
    apply BarTriangular.letter_grade
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun d : ℤ => d - 1) (MatrixBar.homogeneous v hy)
  have hTensor : DiagonalBar.Prism.tensor w =
      BarTriangular.letter a₀ * (BarTriangular.letter c₀ *
        (BarTriangular.letter e₀ * BarTriangular.letter h₀)) := by
    change BarTriangular.letter a₀ * (BarTriangular.letter c₀ *
      (BarTriangular.letter e₀ * (BarTriangular.letter h₀ * (1 : DiagonalBar.V k (Index k T))))) = _
    rw [mul_one]
  have hWord : DiagonalBar.Prism.tensor w ∈ Homogeneous k g₀ ((q₁ - 1) + ((q₂ - 1) + ((q₃ - 1) + (q₄ - 1)))) :=
    hTensor.symm ▸ BarTriangular.grade_mul (hLetter q₁ a)
      (BarTriangular.grade_mul (hLetter q₂ c) (BarTriangular.grade_mul (hLetter q₃ e) (hLetter q₄ h)))
  have hGr : DiagonalBar.Grade g₀ (((q₁ - 1) + ((q₂ - 1) + ((q₃ - 1) + (q₄ - 1)))) + p)
      (DiagonalBar.Prism.ev (z.co r) s w) := z.grade r s (labels w) hWord
  refine ⟨decode k T (DiagonalBar.Prism.ev (z.co r) s w), ?_⟩
  change decode k T (DiagonalBar.Prism.ev (z.co r) s w) ∈ good k T (p + q₁ + q₂ + q₃ + q₄ - 3)
  apply MatrixBar.decode_degree
  intro y hy
  have hr := hGr y hy
  change y.1 - 1 = ((q₁ - 1) + ((q₂ - 1) + ((q₃ - 1) + (q₄ - 1)))) + p at hr
  omega

theorem originalPrismNativeQuaternaryCoeff_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val =
      decode k T (DiagonalBar.Prism.ev (z.co r) s [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]) := rfl

theorem originalPrismNativeQuaternaryCoeff_encode31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    MatrixBar.encode (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h) =
      DiagonalBar.Prism.ev (z.co r) s [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)] := by
  apply MatrixBar.injective (k := k) (T := T)
  exact (MatrixBar.read_encode _).trans
    (originalPrismNativeQuaternaryCoeff_value31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h)

#print axioms originalPrismNativeQuaternaryCoeff31
#print axioms originalPrismNativeQuaternaryCoeff_value31
#print axioms originalPrismNativeQuaternaryCoeff_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
