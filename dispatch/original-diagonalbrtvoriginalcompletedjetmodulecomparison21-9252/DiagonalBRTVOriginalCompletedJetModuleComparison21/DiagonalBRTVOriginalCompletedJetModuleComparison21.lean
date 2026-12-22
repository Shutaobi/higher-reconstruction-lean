import HigherReconstruction.DiagonalBRTVOriginalCompletedTensorJetLinear21
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Associativity with the actual quotient scalars, followed by the
existing finite-jet coefficient equivalence. No flatness or ordinary
tensor identity for the completed coefficient rings is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian ContactDescent.Disk
open scoped TensorProduct
universe u v w z
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K]

theorem originalCompletedCoefficientTower21 :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    IsScalarTower k (P k I) (P K I) := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  apply IsScalarTower.of_algebraMap_eq
  intro c
  calc
    algebraMap k (P K I) c = MvPowerSeries.C (algebraMap k K c) :=
      MvPowerSeries.algebraMap_apply
    _ = originalCompletedCoefficientMap21 k K I (MvPowerSeries.C c) :=
      (MvPowerSeries.map_C (algebraMap k K) c).symm
    _ = algebraMap (P k I) (P K I) (algebraMap k (P k I) c) := rfl

variable [Fintype I] [DecidableEq I]
attribute [local instance] originalJetAlgebra21

variable (n : ℕ) (M : Type z) [AddCommGroup M] [Module (P k I) M] [Module k M]
  [Module (Layer k I n) M] [IsScalarTower (P k I) (Layer k I n) M]
  [IsScalarTower k (P k I) M] [IsScalarTower k (Layer k I n) M]

def originalCompletedJetModuleComparison21 :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    letI : IsScalarTower k (P k I) (P K I) := originalCompletedCoefficientTower21 k K I
    (P K I ⊗[P k I] M) ≃ₗ[k] (K ⊗[k] M) := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  letI : IsScalarTower k (P k I) (P K I) := originalCompletedCoefficientTower21 k K I
  let J := Layer k I n
  let e : (M ⊗[P k I] P K I) ≃ₗ[J] (M ⊗[J] Layer K I n) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (P k I) J J M (P K I)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl J M) (originalCompletedTensorJetLinear21 k K I n))
  exact ((TensorProduct.comm (P k I) (P K I) M).restrictScalars k).trans
    ((e.restrictScalars k).trans (originalJetModuleTensor21 (k:=k) (K:=K) (J:=I) n M))

theorem originalCompletedJetModuleComparison_tmul21 (b : P K I) (x : M) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    letI : IsScalarTower k (P k I) (P K I) := originalCompletedCoefficientTower21 k K I
    originalCompletedJetModuleComparison21 k K I n M (b ⊗ₜ[P k I] x) =
      originalJetModuleTensor21 (k:=k) (K:=K) (J:=I) n M
        (x ⊗ₜ[Layer k I n] originalCompletedTensorJetReduction21 k K I n
          (b ⊗ₜ[P k I] (1 : Layer k I n))) := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  letI : IsScalarTower k (P k I) (P K I) := originalCompletedCoefficientTower21 k K I
  let J := Layer k I n
  change originalJetModuleTensor21 (k:=k) (K:=K) (J:=I) n M
    (TensorProduct.congr (LinearEquiv.refl J M) (originalCompletedTensorJetLinear21 k K I n)
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange (P k I) J J M (P K I)).symm
        ((TensorProduct.comm (P k I) (P K I) M) (b ⊗ₜ[P k I] x)))) = _
  rw [TensorProduct.comm_tmul,TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.congr_tmul,LinearEquiv.refl_apply,originalCompletedTensorJetLinear_tmul21]

#print axioms originalCompletedCoefficientTower21
#print axioms originalCompletedJetModuleComparison21
#print axioms originalCompletedJetModuleComparison_tmul21
end HigherReconstruction.PointRecovery.Morita.Z2
end
