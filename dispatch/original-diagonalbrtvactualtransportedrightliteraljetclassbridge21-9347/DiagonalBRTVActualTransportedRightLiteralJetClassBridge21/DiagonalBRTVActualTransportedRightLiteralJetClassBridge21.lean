import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldCohomClassEquiv21
import HigherReconstruction.DiagonalBRTVOriginalCompletedJetModuleComparison21

/-! The source half for the same recorded Z: field tensor classes to
the exact completed tensor module via V⁻¹ and β⁻¹. This needs the
finite jet action but does not mention the refolded target or flatness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalTower (Cochain)
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralJetClassBridge21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1))) :
    let D := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k A₀
    let M := DiagonalClasses.H D (n+1)
    letI : Module (Layer k I r) M := m
    letI : Module k M := Module.compHom M φ
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    ∀ (_ : IsScalarTower A₀ (Layer k I r) M) (_ : IsScalarTower k (Layer k I r) M),
    let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
    DiagonalClasses.H C (n+1) ≃+ (B₀ ⊗[A₀] M) :=
  fun hA hk =>
    let D : Cochain A₀ := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k A₀
    let M := DiagonalClasses.H D (n+1)
    letI : Module (Layer k I r) M := m
    letI : Module k M := Module.compHom M φ
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    letI : IsScalarTower A₀ (Layer k I r) M := hA
    letI : IsScalarTower k (Layer k I r) M := hk
    letI : IsScalarTower k A₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    letI : IsScalarTower k A₀ B₀ := Z2.originalCompletedCoefficientTower21 k K I
    let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
    let V : (K ⊗[k] M) ≃ₗ[K] DiagonalClasses.H C (n+1) :=
      (actualTransportedRightLiteralFieldCohomClassEquiv21 (K:=K) hb Z n).val
    let β : (B₀ ⊗[A₀] M) ≃ₗ[k] (K ⊗[k] M) :=
      Z2.originalCompletedJetModuleComparison21 k K I r M
    V.symm.toAddEquiv.trans β.symm.toAddEquiv

#print axioms actualTransportedRightLiteralJetClassBridge21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
