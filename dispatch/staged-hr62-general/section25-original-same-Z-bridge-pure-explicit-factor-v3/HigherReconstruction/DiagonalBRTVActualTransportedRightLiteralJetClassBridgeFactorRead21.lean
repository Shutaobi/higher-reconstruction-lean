import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassBridge21

/-! Expose the constructor of the strict 9347 additive bridge as an
equality of bundled maps, before evaluating at any class. This keeps the
field and jet inverse terms opaque during later pointwise transport. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalTower (Cochain)
open ContactDescent.Disk
open DiagonalEnriched.NativeCoefficientTensor21
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralJetClassBridge_factors21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1))) :
    let D : Cochain A₀ := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k A₀
    let M := DiagonalClasses.H D (n+1)
    letI : Module (Layer k I r) M := m
    letI : Module k M := Module.compHom M φ
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    ∀ (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M),
    letI : IsScalarTower A₀ (Layer k I r) M := hA
    letI : IsScalarTower k (Layer k I r) M := hk
    letI : IsScalarTower k A₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    letI : IsScalarTower k A₀ B₀ := Z2.originalCompletedCoefficientTower21 k K I
    let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
    let V : (K ⊗[k] M) ≃ₗ[K] DiagonalClasses.H C (n+1) :=
      (actualTransportedRightLiteralFieldCohomClassEquiv21 (K:=K) hb Z n).val
    let β : (B₀ ⊗[A₀] M) ≃ₗ[k] (K ⊗[k] M) := Z2.originalCompletedJetModuleComparison21 k K I r M
    actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk =
      V.symm.toAddEquiv.trans β.symm.toAddEquiv :=
  fun _ _ => rfl

#print axioms actualTransportedRightLiteralJetClassBridge_factors21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
