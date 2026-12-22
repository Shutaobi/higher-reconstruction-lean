import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! The first actual native ternary coefficient read of the given
original Relative. The path i → j → l → m is stored target-first
as [a,c,e]. The native output degree is p+q₁+q₂+q₃−2. No new
cochain or ternary differential or profile law is being asserted. -/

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

def originalPrismNativeTernaryCoeff31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    (M.reduced (time i t) (time m t)).X (p + q₁ + q₂ + q₃ - 2) := by
  let g₀ := MatrixBar.g (k := k) (T := T)
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
  have hLetter (q : ℤ) (v : space k T q) :
      BarTriangular.letter (MatrixBar.encode v) ∈ Homogeneous k g₀ (q - 1) := by
    apply BarTriangular.letter_grade
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous v hy)
  have hTensor : DiagonalBar.Prism.tensor w =
      BarTriangular.letter a₀ * (BarTriangular.letter c₀ * BarTriangular.letter e₀) := by
    change BarTriangular.letter a₀ * (BarTriangular.letter c₀ *
      (BarTriangular.letter e₀ * (1 : DiagonalBar.V k (Index k T)))) = _
    rw [mul_one]
  have hWord : DiagonalBar.Prism.tensor w ∈
      Homogeneous k g₀ ((q₁ - 1) + ((q₂ - 1) + (q₃ - 1))) :=
    hTensor.symm ▸ BarTriangular.grade_mul (hLetter q₁ a)
      (BarTriangular.grade_mul (hLetter q₂ c) (hLetter q₃ e))
  have hGr : DiagonalBar.Grade g₀ (((q₁ - 1) + ((q₂ - 1) + (q₃ - 1))) + p)
      (DiagonalBar.Prism.ev (z.co r) m w) := z.grade r m (labels w) hWord
  refine ⟨decode k T (DiagonalBar.Prism.ev (z.co r) m w), ?_⟩
  change decode k T (DiagonalBar.Prism.ev (z.co r) m w) ∈ good k T (p + q₁ + q₂ + q₃ - 2)
  apply MatrixBar.decode_degree
  intro y hy
  have hr := hGr y hy
  change y.1 - 1 = (q₁ - 1) + ((q₂ - 1) + (q₃ - 1)) + p at hr
  omega

theorem originalPrismNativeTernaryCoeff_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val =
      decode k T (DiagonalBar.Prism.ev (z.co r) m
        [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]) := rfl

theorem originalPrismNativeTernaryCoeff_encode31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    MatrixBar.encode (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e) =
      DiagonalBar.Prism.ev (z.co r) m
        [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)] := by
  apply MatrixBar.injective (k := k) (T := T)
  exact (MatrixBar.read_encode _).trans
    (originalPrismNativeTernaryCoeff_value31 M ad p q₁ q₂ q₃ z r i j l m t a c e)

#print axioms originalPrismNativeTernaryCoeff31
#print axioms originalPrismNativeTernaryCoeff_value31
#print axioms originalPrismNativeTernaryCoeff_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
