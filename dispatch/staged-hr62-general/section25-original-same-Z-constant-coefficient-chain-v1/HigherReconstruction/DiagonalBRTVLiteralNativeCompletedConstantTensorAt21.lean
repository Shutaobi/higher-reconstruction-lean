import HigherReconstruction.DiagonalBRTVLiteralNativeHomCoefficientTensorChain21
import HigherReconstruction.DiagonalBRTVOriginalCompletedCoefficientMap21
import HigherReconstruction.DiagonalCoordinateFrame

/-! At one genuine Upper degree, extend the literal k-linear unit-tensor
map by K-linearity. The only scalar compatibility is the equality of
the actual constant-series images. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def literalNativeCompletedConstantTensorAt21 (Q : Label F) (j : ℤ) :
    letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
    let φ := algebraMap k A₀
    let ψ := algebraMap K B₀
    let D := H (castProbe Q) (castProbe Q)
    let Q₁ := literalEntryCoeffLabel21 (algebraMap A₀ B₀) Q
    let D₁ := H (castProbe Q₁) (castProbe Q₁)
    let X := DiagonalTensor.forget φ D
    let Y := DiagonalTensor.forget ψ D₁
    let J := literalNativeHomCoefficientTensorChain21 φ ψ Q Q
    { L : (K ⊗[k] X.X j) →ₗ[K] Y.X j //
      ∀ (c : K) (x : X.X j),
        L (c ⊗ₜ[k] x) = J.app j ((MvPowerSeries.C c : B₀) ⊗ₜ[A₀] (show D.X j from x)) } := by
  letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let D := H (castProbe Q) (castProbe Q)
  let Q₁ := literalEntryCoeffLabel21 (algebraMap A₀ B₀) Q
  let D₁ := H (castProbe Q₁) (castProbe Q₁)
  let X := DiagonalTensor.forget φ D
  let Y := DiagonalTensor.forget ψ D₁
  let J := literalNativeHomCoefficientTensorChain21 φ ψ Q Q
  letI : Module k (Y.X j) := Module.compHom _ (algebraMap k K)
  letI : IsScalarTower k K (Y.X j) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : SMulCommClass k K (Y.X j) := ⟨fun a c y => by
    change (algebraMap k K a) • (c • y) = c • ((algebraMap k K a) • y)
    rw [← mul_smul,mul_comm (algebraMap k K a) c,mul_smul]⟩
  let e : X.X j →ₗ[k] Y.X j :=
    { toFun := fun x => J.app j ((1 : B₀) ⊗ₜ[A₀] (show D.X j from x))
      map_add' := by
        intro x y
        change J.app j ((1 : B₀) ⊗ₜ[A₀] (show D.X j from x+y)) =
          J.app j ((1 : B₀) ⊗ₜ[A₀] (show D.X j from x)) +
          J.app j ((1 : B₀) ⊗ₜ[A₀] (show D.X j from y))
        rw [TensorProduct.tmul_add,map_add]
      map_smul' := by
        intro a x
        let x₀ : D.X j := x
        have h : (algebraMap A₀ B₀) (φ a) = ψ (algebraMap k K a) := by
          change (MvPowerSeries.map (algebraMap k K)) (MvPowerSeries.C a) =
            (MvPowerSeries.C (algebraMap k K a) : B₀)
          exact MvPowerSeries.map_C (algebraMap k K) a
        change J.app j ((1 : B₀) ⊗ₜ[A₀] (φ a • x₀)) =
          ψ (algebraMap k K a) • J.app j ((1 : B₀) ⊗ₜ[A₀] x₀)
        calc
          _ = J.app j ((φ a • (1 : B₀)) ⊗ₜ[A₀] x₀) :=
            congrArg (J.app j) (TensorProduct.smul_tmul (φ a) (1 : B₀) x₀).symm
          _ = J.app j (ψ (algebraMap k K a) ⊗ₜ[A₀] x₀) :=
            congrArg (fun b : B₀ => J.app j (b ⊗ₜ[A₀] x₀)) (by
              rw [Algebra.smul_def,mul_one,h])
          _ = J.app j (ψ (algebraMap k K a) • ((1 : B₀) ⊗ₜ[A₀] x₀)) :=
            congrArg (J.app j) (TensorProduct.tmul_eq_smul_one_tmul (ψ (algebraMap k K a)) x₀)
          _ = _ := (J.app j).map_smul _ _ }
  let f : K →ₗ[K] (X.X j →ₗ[k] Y.X j) :=
    { toFun := fun c => c • e
      map_add' := fun a c => add_smul a c e
      map_smul' := fun a c => mul_smul a c e }
  refine ⟨TensorProduct.AlgebraTensorModule.lift f,?_⟩
  intro c x
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  let x₀ : D.X j := x
  change ψ c • J.app j ((1 : B₀) ⊗ₜ[A₀] x₀) = J.app j ((MvPowerSeries.C c : B₀) ⊗ₜ[A₀] x₀)
  exact ((J.app j).map_smul (ψ c) ((1 : B₀) ⊗ₜ[A₀] x₀)).symm.trans
    (congrArg (J.app j) (TensorProduct.tmul_eq_smul_one_tmul (ψ c) x₀).symm)

#print axioms literalNativeCompletedConstantTensorAt21
end HigherReconstruction.PointRecovery.Morita.Z2
end
