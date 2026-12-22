import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientMatrix21
import HigherReconstruction.DiagonalBRTVMatrixDG

/-! Actual signed Φ on two pure tensors of the same recorded End. This
is the original product at the same integer grade, before installing
the multiplication on the field-tensor cochain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H Ar op idP)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

private theorem literalPhi_scaledMatrix_mul21 {S A B : Type*} [Fintype S] [CommRing A] [CommRing B]
    (g : A →+* B) (a b : B) (x y : Matrix S S A) :
    (a*b) • (x*y).map g = (a • x.map g) * (b • y.map g) := by
  ext i j : 1
  change (a*b) * g ((x*y) i j) = ((a • x.map g) * (b • y.map g)) i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finset.mul_sum,
    Matrix.smul_apply, map_mul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  ac_rfl

theorem actualTransportedRightLiteralConstantCoefficient_pure_mul21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    {i j n : ℤ} (e : i+j=n) (c d : K)
    (x : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) i)
    (y : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let X := DiagonalTensor.forget (algebraMap k A₀) (Z2.literalNativeScalarEnd21 Z.val)
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    let v (r : ℤ) (a : K) (w : X.X r) : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) r :=
      p.val.app r (a ⊗ₜ[k] w)
    v n (c*d) (show X.X n from op e x y) =
      op e (v i c (show X.X i from x)) (v j d (show X.X j from y)) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let X := DiagonalTensor.forget (algebraMap k A₀) (Z2.literalNativeScalarEnd21 Z.val)
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let v (r : ℤ) (a : K) (w : X.X r) : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) r :=
    p.val.app r (a ⊗ₜ[k] w)
  have hRead (r : ℤ) (a : K)
      (w : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) r) :
      Z2.matrix (v r a (show X.X r from w)) = (MvPowerSeries.C a : B₀) • (Z2.matrix w).map g :=
    actualTransportedRightLiteralConstantCoefficient_matrix21 (K:=K) hb Z r a w
  apply Z2.injective
  calc
    _ = (MvPowerSeries.C (c*d) : B₀) • (Z2.matrix (op e x y)).map g :=
      hRead n (c*d) (op e x y)
    _ = ((MvPowerSeries.C c : B₀) • (Z2.matrix x).map g) *
        ((MvPowerSeries.C d : B₀) • (Z2.matrix y).map g) := by
      rw [Z2.mul e x y, map_mul (MvPowerSeries.C : K →+* B₀) c d]
      exact literalPhi_scaledMatrix_mul21 g (MvPowerSeries.C c) (MvPowerSeries.C d)
        (Z2.matrix x) (Z2.matrix y)
    _ = Z2.matrix (op e (v i c (show X.X i from x)) (v j d (show X.X j from y))) := by
      rw [Z2.mul e, hRead i c x, hRead j d y]

#print axioms actualTransportedRightLiteralConstantCoefficient_pure_mul21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
