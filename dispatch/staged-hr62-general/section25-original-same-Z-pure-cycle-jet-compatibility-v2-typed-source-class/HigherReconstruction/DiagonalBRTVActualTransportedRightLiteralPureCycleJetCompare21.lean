import HigherReconstruction.DiagonalBRTVOriginalCompletedJetModuleConstantInverse21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomCoefficientTensorChain21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralVariablePowerBoundary21

/-! The given transported right-Hull Z and its literal coefficient
refold use identical chosen cycle representatives in the pure-tensor
comparison. The only supplied map datum is a raw application in this
degree for the specified comparison chain. No flat H result or
quasi-isomorphism of that chain is used here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Chain)
open DiagonalClasses (cycles cls onCycles onH onH_cls)
open DiagonalEnriched.NativeCoefficientTensor21
open ContactDescent.Disk SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k I K : Type u} [Field k] [Field K] [Algebra k K] [Fintype I] [DecidableEq I]
  {F : P k I} {b : I → P k I}

theorem actualTransportedRightLiteralPureCycleJetCompare21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (j : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j))
    (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) j) :
    let D := Z2.literalNativeScalarEnd21 Z.val
    let M := DiagonalClasses.H D j
    letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
    letI : IsScalarTower k (P k I) (P K I) := Z2.originalCompletedCoefficientTower21 k K I
    letI : Module (Layer k I r) M := m
    letI : Module k M := Module.compHom M (algebraMap k (P k I))
    letI : IsScalarTower k (P k I) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let φ := algebraMap k (P k I)
    let ψ := algebraMap K (P K I)
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap (P k I) (P K I)) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let J₁ := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
    let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
    ∀ hA : IsScalarTower (P k I) (Layer k I r) M,
    ∀ hk : IsScalarTower k (Layer k I r) M,
      letI : IsScalarTower (P k I) (Layer k I r) M := hA
      letI : IsScalarTower k (Layer k I r) M := hk
      ∀ Φ : Chain C (DiagonalTensor.forget ψ D₁),
        Φ.app j (c ⊗ₜ[k] (DiagonalDGA.reduceCycle φ z).val) =
            J₁.app j ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] z.val) →
        (Z2.originalCompletedJetModuleComparison21 k K I r M).symm
            (c ⊗ₜ[k] cls D j z) = (MvPowerSeries.C c : P K I) ⊗ₜ[P k I] cls D j z ∧
          onH Φ j (cls C j (nativeCoefficientTensorCycles21 K (DiagonalTensor.forget φ D) j
            (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))) =
          DiagonalDGA.reduceH ψ D₁ j
            (cls D₁ j (onCycles J₁ j (nativeCoefficientTensorCycles21 (P K I) D j
              ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] z)))) := by
  let D := Z2.literalNativeScalarEnd21 Z.val
  let M := DiagonalClasses.H D j
  letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
  letI : IsScalarTower k (P k I) (P K I) := Z2.originalCompletedCoefficientTower21 k K I
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M (algebraMap k (P k I))
  letI : IsScalarTower k (P k I) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let φ := algebraMap k (P k I)
  let ψ := algebraMap K (P K I)
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap (P k I) (P K I)) Z.val
  let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let J₁ : Chain (nativeCoefficientTensor21 (P K I) D) D₁ :=
    Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  refine fun hA hk Φ hΦ => ?_
  letI : IsScalarTower (P k I) (Layer k I r) M := hA
  letI : IsScalarTower k (Layer k I r) M := hk
  refine ⟨Z2.originalCompletedJetModuleComparison_symm_constant21 k K I r M c (cls D j z),?_⟩
  let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
  let zs : cycles C j := nativeCoefficientTensorCycles21 K (DiagonalTensor.forget φ D) j
    (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z)
  let bcy := nativeCoefficientTensorCycles21 (P K I) D j
    ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] z)
  let w := onCycles J₁ j bcy
  have hCycle : onCycles Φ j zs = DiagonalDGA.reduceCycle ψ w := by
    apply Subtype.ext
    change Φ.app j zs.val = J₁.app j bcy.val
    simpa only [zs,bcy,nativeCoefficientTensorCycles_tmul_val21] using hΦ
  change onH Φ j (cls C j zs) = DiagonalDGA.reduceH ψ D₁ j (cls D₁ j w)
  exact (onH_cls Φ zs).trans
    ((congrArg (cls (DiagonalTensor.forget ψ D₁) j) hCycle).trans (DiagonalDGA.reduceH_cls ψ w).symm)

#print axioms actualTransportedRightLiteralPureCycleJetCompare21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
