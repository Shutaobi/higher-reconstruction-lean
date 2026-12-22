import HigherReconstruction.DiagonalBRTVOriginalCompletedJetModuleConstantInverse21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralVariablePowerBoundary21

/-! The other independent half of the pure-cycle square: the original β
on the actual cohomology class of this Z, without any chain Φ binder. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open ContactDescent.Disk SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k I K : Type u} [Field k] [Field K] [Algebra k K] [Fintype I] [DecidableEq I]
  {F : P k I} {b : I → P k I}

theorem actualTransportedRightLiteralJetClassConstantInverse21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (j : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j))
    (c : K) (x : DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j) :
    let M := DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j
    letI : Module (Layer k I r) M := m
    letI : Module k M := Module.compHom M (algebraMap k (P k I))
    letI : IsScalarTower k (P k I) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∀ hA : IsScalarTower (P k I) (Layer k I r) M,
    ∀ hk : IsScalarTower k (Layer k I r) M,
      letI : IsScalarTower (P k I) (Layer k I r) M := hA
      letI : IsScalarTower k (Layer k I r) M := hk
      letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
      letI : IsScalarTower k (P k I) (P K I) := Z2.originalCompletedCoefficientTower21 k K I
      (Z2.originalCompletedJetModuleComparison21 k K I r M).symm (c ⊗ₜ[k] x) =
        (MvPowerSeries.C c : P K I) ⊗ₜ[P k I] x := by
  let M := DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M (algebraMap k (P k I))
  letI : IsScalarTower k (P k I) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine fun hA hk => ?_
  letI : IsScalarTower (P k I) (Layer k I r) M := hA
  letI : IsScalarTower k (Layer k I r) M := hk
  exact Z2.originalCompletedJetModuleComparison_symm_constant21 k K I r M c x

#print axioms actualTransportedRightLiteralJetClassConstantInverse21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
