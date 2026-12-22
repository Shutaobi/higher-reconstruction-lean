import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedConstantTensorAt21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralVariablePowerBoundary21

/-! The raw coefficient chain for the already given Z: the same j_B
acts on constant tensors, without any jet or flat cohomology witness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Chain)
open DiagonalEnriched.NativeCoefficientTensor21
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralConstantCoefficientChain21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let φ := algebraMap k A₀
    let ψ := algebraMap K B₀
    let D := Z2.literalNativeScalarEnd21 Z.val
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let X := DiagonalTensor.forget φ D
    let Y := DiagonalTensor.forget ψ D₁
    let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
    { Φ : Chain (nativeCoefficientTensor21 K X) Y //
      ∀ (j : ℤ) (c : K) (x : X.X j),
        Φ.app j (c ⊗ₜ[k] x) =
          J.app j ((MvPowerSeries.C c : B₀) ⊗ₜ[A₀] (show D.X j from x)) } := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let X := DiagonalTensor.forget φ D
  let Y := DiagonalTensor.forget ψ D₁
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let r (j : ℤ) := Z2.literalNativeCompletedConstantTensorAt21 (k:=k) (K:=K) (I:=I) Z.val j
  let Φ : Chain (nativeCoefficientTensor21 K X) Y :=
    { app := fun j => (r j).val
      comm := by
        intro j t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul c x =>
          change Y.d j ((r j).val (c ⊗ₜ[k] x)) =
            (r (j+1)).val ((X.d j).baseChange K (c ⊗ₜ[k] x))
          rw [LinearMap.baseChange_tmul,(r j).property c x,(r (j+1)).property c (X.d j x)]
          let x₀ : D.X j := x
          let c₀ : B₀ := MvPowerSeries.C c
          have h := J.comm j (c₀ ⊗ₜ[A₀] x₀)
          change D₁.d j (J.app j (c₀ ⊗ₜ[A₀] x₀)) =
            J.app (j+1) ((D.d j).baseChange B₀ (c₀ ⊗ₜ[A₀] x₀)) at h
          rw [LinearMap.baseChange_tmul] at h
          exact h
        | add t t' ht ht' => simp only [map_add,ht,ht'] }
  exact ⟨Φ,fun j c x => (r j).property c x⟩

#print axioms actualTransportedRightLiteralConstantCoefficientChain21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
