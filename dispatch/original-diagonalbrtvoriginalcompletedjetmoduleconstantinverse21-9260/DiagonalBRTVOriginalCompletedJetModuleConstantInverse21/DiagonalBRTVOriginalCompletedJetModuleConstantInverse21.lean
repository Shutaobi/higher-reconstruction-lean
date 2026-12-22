import HigherReconstruction.DiagonalBRTVOriginalCompletedJetModuleComparison21

/-! Read the inverse of the actual completed-to-field jet comparison
on a pure tensor with one constant coefficient. This uses neither a
flatness premise nor a choice of an equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open ContactFormal.Adic (cut)
open ContactFormal.Series (coordIdeal)
open ContactDescent.Disk
open scoped TensorProduct
universe u v w z
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K]
  [Fintype I] [DecidableEq I]
variable (n : ℕ) (M : Type z) [AddCommGroup M] [Module (P k I) M] [Module k M]
  [Module (Layer k I n) M] [IsScalarTower (P k I) (Layer k I n) M]
  [IsScalarTower k (P k I) M] [IsScalarTower k (Layer k I n) M]

theorem originalCompletedJetModuleComparison_symm_constant21 (c : K) (x : M) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    letI : IsScalarTower k (P k I) (P K I) := originalCompletedCoefficientTower21 k K I
    (originalCompletedJetModuleComparison21 k K I n M).symm (c ⊗ₜ[k] x) =
      (MvPowerSeries.C c : P K I) ⊗ₜ[P k I] x := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  letI : IsScalarTower k (P k I) (P K I) := originalCompletedCoefficientTower21 k K I
  let E := originalCompletedTensorJetReduction21 k K I n
  let q := cut (k:=k) (coordIdeal k I) n
  let q₁ := cut (k:=K) (coordIdeal K I) n
  let β := originalCompletedJetModuleComparison21 k K I n M
  have hcut : E ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] (1 : Layer k I n)) =
      c • (1 : Layer K I n) := by
    calc
      _ = E ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] q 1) :=
        congrArg (fun y : Layer k I n => E ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] y))
          (map_one q).symm
      _ = q₁ (originalCompletedCoefficientMap21 k K I 1 * MvPowerSeries.C c) :=
        originalCompletedTensorJetReduction_tmul_cut21 k K I n (MvPowerSeries.C c) 1
      _ = q₁ (MvPowerSeries.C c) := by rw [map_one,one_mul]
      _ = algebraMap K (Layer K I n) c := q₁.commutes c
      _ = _ := by rw [Algebra.smul_def,mul_one]
  have hβ : β ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] x) = c ⊗ₜ[k] x := by
    change originalCompletedJetModuleComparison21 k K I n M
      ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] x) = _
    rw [originalCompletedJetModuleComparison_tmul21,hcut]
    have ht := originalJetModuleTensor_tmul21 (k:=k) (K:=K) (J:=I) n M x (1 : Layer k I n) c
    rw [map_one,one_smul] at ht
    exact ht
  exact β.injective ((β.apply_symm_apply (c ⊗ₜ[k] x)).trans hβ.symm)

#print axioms originalCompletedJetModuleComparison_symm_constant21
end HigherReconstruction.PointRecovery.Morita.Z2
end
