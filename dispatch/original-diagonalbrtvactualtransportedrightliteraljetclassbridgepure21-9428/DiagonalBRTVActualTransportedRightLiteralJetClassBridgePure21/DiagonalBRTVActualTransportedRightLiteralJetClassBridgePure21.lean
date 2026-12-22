import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassBridgeFactorRead21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassConstantInverse21

/-! Read just the independently checked source half on a pure class.
There is no target equivalence or completed-flat premise in this read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Cochain Chain Quasi)
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles cls onH)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralJetClassBridge_pure21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1)))
    (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) (n+1)) :
    let D := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k A₀
    let M := DiagonalClasses.H D (n+1)
    letI : Module (Layer k I r) M := m
    letI : Module k M := Module.compHom M φ
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    ∀ (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M),
    let X := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K X
    let x := cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
      (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
    let L := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
    L x = (MvPowerSeries.C c : B₀) ⊗ₜ[A₀] cls D (n+1) z := by
  let D : Cochain A₀ := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let M := DiagonalClasses.H D (n+1)
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  refine fun hA hk => ?_
  letI : IsScalarTower A₀ (Layer k I r) M := hA
  letI : IsScalarTower k (Layer k I r) M := hk
  letI : IsScalarTower k A₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower k A₀ B₀ := Z2.originalCompletedCoefficientTower21 k K I
  let X := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K X
  let V := actualTransportedRightLiteralFieldCohomClassEquiv21 (K:=K) hb Z n
  let β : (B₀ ⊗[A₀] M) ≃ₗ[k] (K ⊗[k] M) := Z2.originalCompletedJetModuleComparison21 k K I r M
  let w : M := cls D (n+1) z
  let x : DiagonalClasses.H C (n+1) :=
    cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
      (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
  have hV : V.val.symm x = c ⊗ₜ[k] w :=
    (congrArg (fun v : DiagonalClasses.H C (n+1) => V.val.symm v) (V.property c z).symm).trans
      (V.val.symm_apply_apply _)
  have hβ : β.symm (c ⊗ₜ[k] w) = (MvPowerSeries.C c : B₀) ⊗ₜ[A₀] w :=
    actualTransportedRightLiteralJetClassConstantInverse21 (K:=K) hb Z r (n+1) m c w hA hk
  let U := DiagonalClasses.H C (n+1)
  let W := K ⊗[k] M
  let Y := B₀ ⊗[A₀] M
  let L : U ≃+ Y := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
  let f₁ : U ≃+ W := V.val.symm.toAddEquiv
  let f₂ : W ≃+ Y := β.symm.toAddEquiv
  have hFact : L = f₁.trans f₂ :=
    actualTransportedRightLiteralJetClassBridge_factors21 (K:=K) hb Z r n m hA hk
  have hProj : L x = (f₁.trans f₂) x :=
    congrArg (fun q : U ≃+ Y => q x) hFact
  have hApp : (f₁.trans f₂) x = f₂ (f₁ x) := AddEquiv.trans_apply f₁ f₂ x
  have hFirst : f₁ x = c ⊗ₜ[k] w :=
    (LinearEquiv.coe_addEquiv_apply V.val.symm x).trans hV
  have hSecond : f₂ (c ⊗ₜ[k] w) = (MvPowerSeries.C c : B₀) ⊗ₜ[A₀] w :=
    (LinearEquiv.coe_addEquiv_apply β.symm (c ⊗ₜ[k] w)).trans hβ
  exact hProj.trans (hApp.trans ((congrArg (fun q : W => f₂ q) hFirst).trans hSecond))

#print axioms actualTransportedRightLiteralJetClassBridge_pure21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
