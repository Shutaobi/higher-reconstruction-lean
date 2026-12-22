import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldCohomClassEquiv21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatCohomology21
import HigherReconstruction.DiagonalBRTVOriginalCompletedJetModuleComparison21

/-! The reference comparison on the actual recorded native Z. The completion
flatness input is for the original power-series coefficient map. The finite
jet comparison is used only as an additive equivalence; this does not yet
identify the reference comparison with the induced map of the chain Φ. -/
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

def actualTransportedRightLiteralJetFlatAddEquiv21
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
    ∀ (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M)
      (flat : Module.Flat A₀ B₀),
    let ψ := algebraMap K B₀
    let X := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K X
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let Y := DiagonalTensor.forget ψ D₁
    DiagonalClasses.H C (n+1) ≃+ DiagonalClasses.H Y (n+1) := by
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
  let V : (K ⊗[k] M) ≃ₗ[K] DiagonalClasses.H C (n+1) :=
    (actualTransportedRightLiteralFieldCohomClassEquiv21 (K:=K) hb Z n).val
  exact (((V.symm.toAddEquiv.trans β.symm.toAddEquiv).trans e.toAddEquiv).trans ρ)

#print axioms actualTransportedRightLiteralJetFlatAddEquiv21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
