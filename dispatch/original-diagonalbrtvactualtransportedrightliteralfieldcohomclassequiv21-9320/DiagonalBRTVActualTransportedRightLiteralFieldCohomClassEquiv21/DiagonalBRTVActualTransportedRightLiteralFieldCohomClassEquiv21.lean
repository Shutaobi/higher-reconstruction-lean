import HigherReconstruction.DiagonalBRTVNativeCochainFlatCohomology21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralVariablePowerBoundary21
import HigherReconstruction.DiagonalDGAClasses
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The original A-valued classes of the same Z map to the native field
tensor cohomology through restriction and then field-flat extension.
The equivalence is typed and read on the exact original cycle classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalClasses (cycles cls)
open DiagonalEnriched.NativeCoefficientTensor21
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}

def actualTransportedRightLiteralFieldCohomClassEquiv21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (n : ℤ) :
    let D := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k (P k I)
    let M := DiagonalClasses.H D (n+1)
    letI : Module k M := Module.compHom M φ
    let E := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K E
    { V : (K ⊗[k] M) ≃ₗ[K] DiagonalClasses.H C (n+1) //
      ∀ (c : K) (z : cycles D (n+1)),
        V (c ⊗ₜ[k] cls D (n+1) z) =
          cls C (n+1) (nativeCoefficientTensorCycles21 K E (n+1)
            (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z)) } := by
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k (P k I)
  let M := DiagonalClasses.H D (n+1)
  letI : Module k M := Module.compHom M φ
  let E := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K E
  let N := DiagonalClasses.H E (n+1)
  letI : Module.Free k K := Module.Free.of_divisionRing k K
  letI : Module.Flat k K := Module.Flat.of_free
  let ρ₀ := DiagonalDGA.reduceH φ D (n+1)
  let ρ : M ≃ₗ[k] N :=
    { toEquiv := ρ₀.toEquiv
      map_add' := ρ₀.map_add
      map_smul' := by
        intro a x
        change ρ₀ (φ a • x) = a • ρ₀ x
        exact DiagonalDGA.reduceH_smul φ a x }
  let P₁ : (K ⊗[k] M) ≃ₗ[K] (K ⊗[k] N) :=
    LinearEquiv.baseChange (R:=k) (A:=K) (M:=M) (N:=N) ρ
  let P₂ : (K ⊗[k] N) ≃ₗ[K] DiagonalClasses.H C (n+1) :=
    (nativeFlatCohomologyWithCycleRead21 K E n).val
  refine ⟨P₁.trans P₂,?_⟩
  intro c z
  let z₀ : cycles E (n+1) := DiagonalDGA.reduceCycle φ z
  have hρ : ρ (cls D (n+1) z) = cls E (n+1) z₀ :=
    DiagonalDGA.reduceH_cls φ z
  have h₁ : P₁ (c ⊗ₜ[k] cls D (n+1) z) = c ⊗ₜ[k] ρ (cls D (n+1) z) := rfl
  change P₂ (P₁ (c ⊗ₜ[k] cls D (n+1) z)) =
    cls C (n+1) (nativeCoefficientTensorCycles21 K E (n+1) (c ⊗ₜ[k] z₀))
  calc
    _ = P₂ (c ⊗ₜ[k] ρ (cls D (n+1) z)) := congrArg (fun y => P₂ y) h₁
    _ = P₂ (c ⊗ₜ[k] cls E (n+1) z₀) := congrArg (fun y : N => P₂ (c ⊗ₜ[k] y)) hρ
    _ = _ := nativeFlatCohomology_tmul_cls21 K E n c z₀

#print axioms actualTransportedRightLiteralFieldCohomClassEquiv21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
