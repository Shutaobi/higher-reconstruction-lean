import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetFlatAddEquiv21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassConstantInverse21

/-! Read the additive reference equivalence on a pure class from exactly the
same native Z. This proof computes V⁻¹ and β⁻¹ before applying the completed
flat cohomology map, and does not involve the chain Φ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Cochain Chain)
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles cls onH)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralJetFlatAddEquiv_pure21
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
    ∀ (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M)
      (flat : Module.Flat A₀ B₀),
    let ψ := algebraMap K B₀
    let X := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K X
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let Y := DiagonalTensor.forget ψ D₁
    letI : Module.Flat A₀ B₀ := flat
    let G := actualTransportedRightLiteralJetFlatAddEquiv21 (K:=K) hb Z r n m hA hk flat
    let x := cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
      (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
    let w : M := cls D (n+1) z
    let e : (B₀ ⊗[A₀] M) ≃ₗ[B₀] DiagonalClasses.H D₁ (n+1) :=
      Z2.literalNativeHomFlatCohomology21 φ ψ Z.val Z.val n
    let ρ : DiagonalClasses.H D₁ (n+1) ≃+ DiagonalClasses.H Y (n+1) :=
      DiagonalDGA.reduceH ψ D₁ (n+1)
    G x = ρ (e ((MvPowerSeries.C c : B₀) ⊗ₜ[A₀] w)) := by
  let D : Cochain A₀ := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let M := DiagonalClasses.H D (n+1)
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  refine fun hA hk flat => ?_
  letI : IsScalarTower A₀ (Layer k I r) M := hA
  letI : IsScalarTower k (Layer k I r) M := hk
  letI : Module.Flat A₀ B₀ := flat
  let ψ := algebraMap K B₀
  let X := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K X
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let D₁ : Cochain B₀ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let Y := DiagonalTensor.forget ψ D₁
  letI : IsScalarTower k A₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower k A₀ B₀ := Z2.originalCompletedCoefficientTower21 k K I
  let β : (B₀ ⊗[A₀] M) ≃ₗ[k] (K ⊗[k] M) :=
    Z2.originalCompletedJetModuleComparison21 k K I r M
  let e : (B₀ ⊗[A₀] M) ≃ₗ[B₀] DiagonalClasses.H D₁ (n+1) :=
    Z2.literalNativeHomFlatCohomology21 φ ψ Z.val Z.val n
  let ρ : DiagonalClasses.H D₁ (n+1) ≃+ DiagonalClasses.H Y (n+1) :=
    DiagonalDGA.reduceH ψ D₁ (n+1)
  let V := actualTransportedRightLiteralFieldCohomClassEquiv21 (K:=K) hb Z n
  let w : M := cls D (n+1) z
  let x : DiagonalClasses.H C (n+1) := cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
    (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
  have hV : V.val.symm x = c ⊗ₜ[k] w :=
    (congrArg (fun z₀ : DiagonalClasses.H C (n+1) => V.val.symm z₀) (V.property c z).symm).trans
      (V.val.symm_apply_apply _)
  have hb₀ : β.symm (c ⊗ₜ[k] w) = (MvPowerSeries.C c : B₀) ⊗ₜ[A₀] w :=
    actualTransportedRightLiteralJetClassConstantInverse21 (K:=K) hb Z r (n+1) m c w hA hk
  change ρ (e (β.symm (V.val.symm x))) = ρ (e ((MvPowerSeries.C c : B₀) ⊗ₜ[A₀] w))
  exact congrArg (fun q : B₀ ⊗[A₀] M => ρ (e q))
    ((congrArg (fun q : K ⊗[k] M => β.symm q) hV).trans hb₀)

#print axioms actualTransportedRightLiteralJetFlatAddEquiv_pure21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
