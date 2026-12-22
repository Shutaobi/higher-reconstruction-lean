import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralPureCycleJetCompare21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21

/-! Use the actual constant-coefficient chain of the same recorded Z in
the pure-cycle square. The two towers are the ones on its finite jet
module. No other comparison chain or guessed pure application is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalClasses (cycles cls onCycles onH)
open DiagonalEnriched.NativeCoefficientTensor21
open ContactDescent.Disk SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k I K : Type u} [Field k] [Field K] [Algebra k K] [Fintype I] [DecidableEq I]
  {F : P k I} {b : I → P k I}

theorem actualTransportedRightLiteralConstantPhiPureCycle21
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
    let Φ := (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
    ∀ hA : IsScalarTower (P k I) (Layer k I r) M,
    ∀ hk : IsScalarTower k (Layer k I r) M,
      letI : IsScalarTower (P k I) (Layer k I r) M := hA
      letI : IsScalarTower k (Layer k I r) M := hk
      (Z2.originalCompletedJetModuleComparison21 k K I r M).symm
          (c ⊗ₜ[k] cls D j z) = (MvPowerSeries.C c : P K I) ⊗ₜ[P k I] cls D j z ∧
        onH Φ j (cls C j (nativeCoefficientTensorCycles21 K (DiagonalTensor.forget φ D) j
          (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))) =
        DiagonalDGA.reduceH ψ D₁ j
          (cls D₁ j (onCycles J₁ j (nativeCoefficientTensorCycles21 (P K I) D j
            ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] z)))) := by
  letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k (P k I)
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  refine fun hA hk => ?_
  exact actualTransportedRightLiteralPureCycleJetCompare21 (K:=K) hb Z r j m c z hA hk p.val
    (p.property j c (DiagonalDGA.reduceCycle φ z).val)

#print axioms actualTransportedRightLiteralConstantPhiPureCycle21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
