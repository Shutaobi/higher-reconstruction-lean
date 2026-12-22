import HigherReconstruction.HHBarCharPrismOriginalNativeSingletonCoeff31

/-! Actual endpoint values of the original two-arrow word.  Each
remaining singleton is read by the same z on its original field Hom. -/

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

theorem originalPrismNativeBinary_front_product31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    decode k T (DiagonalBar.Prism.front (source ad) p (z.co r)
        [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]) =
      (koszulSign k ((p + 1) * q₁) • a.val) *
        (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val := by
  let a₀ := MatrixBar.encode a
  let c₀ := DiagonalBar.Prism.ev (z.co r) j [(MatrixBar.encode c, i)]
  let g₀ := MatrixBar.g (k := k) (T := T)
  let σ := koszulSign k ((p + 1) * q₁)
  have ha : DiagonalBar.Grade g₀ (q₁ - 1) a₀ := by
    intro y hy
    change y.1 - 1 = q₁ - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)
  have hθ : DiagonalBar.θ g₀ (p + 1) a₀ = σ • a₀ := by
    simpa only [sub_add_cancel] using DiagonalBar.theta_grade (p + 1) ha
  have hLeft : decode k T (DiagonalBar.θ g₀ (p + 1) a₀) = σ • a.val := by
    calc
      _ = decode k T (σ • a₀) := congrArg (decode k T) hθ
      _ = σ • decode k T a₀ := (decode k T).map_smul σ a₀
      _ = _ := congrArg (fun y : ordinary k I => σ • y) (MatrixBar.read_encode a)
  have hRight : decode k T c₀ =
      (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val :=
    (originalPrismSingletonNativeCoeff_value31 M ad p q₂ z r i j t c).symm
  calc
    _ = decode k T (MatrixBar.product k T (DiagonalBar.θ g₀ (p + 1) a₀) c₀) := rfl
    _ = decode k T (DiagonalBar.θ g₀ (p + 1) a₀) * decode k T c₀ :=
      MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun y w : ordinary k I => y * w) hLeft hRight

theorem originalPrismNativeBinary_back_product31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    decode k T (DiagonalBar.Prism.back (source ad) (z.co r) l
        [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]) =
      (koszulSign k (p + q₁) •
        (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val) * c.val := by
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let g₀ := MatrixBar.g (k := k) (T := T)
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, j)]
  let v₀ := DiagonalBar.Prism.ev (z.co r) l w
  let σ := koszulSign k (p + q₁)
  have ha : DiagonalBar.Grade g₀ (q₁ - 1) a₀ := by
    intro y hy
    change y.1 - 1 = q₁ - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)
  have hTensor : DiagonalBar.Prism.tensor w = BarTriangular.letter a₀ :=
    (tensor_cons a₀ j []).trans (mul_one (BarTriangular.letter a₀))
  have hWord : DiagonalBar.Prism.tensor w ∈ Homogeneous k g₀ (q₁ - 1) :=
    hTensor.symm ▸ BarTriangular.letter_grade ha
  have hv : DiagonalBar.Grade g₀ ((q₁ - 1) + p) v₀ := z.grade r l (labels w) hWord
  have hDegree : (1 : ℤ) * ((q₁ - 1) + p + 1) = p + q₁ := by omega
  have hθ : DiagonalBar.θ g₀ 1 v₀ = σ • v₀ := by
    simpa only [hDegree] using DiagonalBar.theta_grade 1 hv
  have hVal : decode k T v₀ =
      (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val :=
    (originalPrismSingletonNativeCoeff_value31 M ad p q₁ z r j l t a).symm
  have hLeft : decode k T (DiagonalBar.θ g₀ 1 v₀) =
      σ • (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val := by
    calc
      _ = decode k T (σ • v₀) := congrArg (decode k T) hθ
      _ = σ • decode k T v₀ := (decode k T).map_smul σ v₀
      _ = _ := congrArg (fun y : ordinary k I => σ • y) hVal
  calc
    _ = decode k T (MatrixBar.product k T (DiagonalBar.θ g₀ 1 v₀) c₀) := rfl
    _ = decode k T (DiagonalBar.θ g₀ 1 v₀) * decode k T c₀ := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun y v : ordinary k I => y * v) hLeft (MatrixBar.read_encode c)

#print axioms originalPrismNativeBinary_front_product31
#print axioms originalPrismNativeBinary_back_product31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
