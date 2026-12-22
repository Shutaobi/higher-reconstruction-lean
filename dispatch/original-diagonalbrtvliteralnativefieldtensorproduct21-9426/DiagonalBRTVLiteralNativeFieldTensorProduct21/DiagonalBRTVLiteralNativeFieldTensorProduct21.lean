import HigherReconstruction.DiagonalBRTVLiteralNativeEndZeroLinear21
import HigherReconstruction.DiagonalBRTVNativeCochainCoefficientTensor21

/-! Restriction and field extension of the actual literal Upper
composition. The tensor carrier and differential are exactly the
existing nativeCoefficientTensor21; only the graded operation is added.
The scalar factors have degree zero. The operator is x after y, not
the reversed multiplication or a Koszul transposition. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar op idP idP_closed)
open DiagonalTower (Cochain)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u v

def literalNativeRestrictedComposition21 {k : Type u} {A : Type v} [Field k] [CommRing A]
    (φ : k →+* A) {f : A} (Q : Label f) {i j n : ℤ} (e : i+j=n) :
    let X := DiagonalTensor.forget φ (H (castProbe Q) (castProbe Q))
    X.X i →ₗ[k] X.X j →ₗ[k] X.X n := by
  let X := DiagonalTensor.forget φ (H (castProbe Q) (castProbe Q))
  let O : Ar (castProbe Q) (castProbe Q) i →ₗ[A]
      Ar (castProbe Q) (castProbe Q) j →ₗ[A] Ar (castProbe Q) (castProbe Q) n := op e
  let inner (x : X.X i) : X.X j →ₗ[k] X.X n :=
    { toFun := fun y => O x y
      map_add' := fun y z => (O x).map_add y z
      map_smul' := fun a y => (O x).map_smul (φ a) y }
  exact
    { toFun := inner
      map_add' := fun x y => LinearMap.ext fun z => LinearMap.congr_fun (O.map_add x y) z
      map_smul' := fun a x => LinearMap.ext fun y => LinearMap.congr_fun (O.map_smul (φ a) x) y }

private def literalBilinearFieldTensorRead21 {k K M N P₀ : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P₀] [Module k M] [Module k N] [Module k P₀]
    (f : M →ₗ[k] N →ₗ[k] P₀) :
    { m : (K ⊗[k] M) →ₗ[K] (K ⊗[k] N) →ₗ[K] (K ⊗[k] P₀) //
      ∀ (a b : K) (x : M) (y : N),
        m (a ⊗ₜ[k] x) (b ⊗ₜ[k] y) = (a*b) ⊗ₜ[k] f x y } := by
  let f₁ : M →ₗ[k] (K ⊗[k] N) →ₗ[K] (K ⊗[k] P₀) :=
    (LinearMap.baseChangeHom k K N P₀).comp f
  let f₂ : K →ₗ[K] M →ₗ[k] (K ⊗[k] N) →ₗ[K] (K ⊗[k] P₀) :=
    { toFun := fun a => a • f₁
      map_add' := fun a b => add_smul a b f₁
      map_smul' := fun a b => by
        change (a*b) • f₁ = a • (b • f₁)
        exact mul_smul a b f₁ }
  refine ⟨TensorProduct.AlgebraTensorModule.lift f₂,?_⟩
  intro a b x y
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  change a • ((f x).baseChange K (b ⊗ₜ[k] y)) = (a*b) ⊗ₜ[k] f x y
  rw [LinearMap.baseChange_tmul]
  exact TensorProduct.smul_tmul' a b (f x y)

variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I

abbrev literalNativeFieldTensorSource21 (Q : Label F) : Cochain.{u,u} K :=
  nativeCoefficientTensor21 K (DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q))

def literalNativeFieldTensorMul21 (Q : Label F) {i j n : ℤ} (e : i+j=n) :
    let C := literalNativeFieldTensorSource21 (K:=K) Q
    C.X i →ₗ[K] C.X j →ₗ[K] C.X n :=
  (literalBilinearFieldTensorRead21 (K:=K) (literalNativeRestrictedComposition21 (algebraMap k A₀) Q e)).val

theorem literalNativeFieldTensorMul_tmul21 (Q : Label F) {i j n : ℤ} (e : i+j=n)
    (a b : K) (x : Ar (castProbe Q) (castProbe Q) i) (y : Ar (castProbe Q) (castProbe Q) j) :
    let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
    literalNativeFieldTensorMul21 (K:=K) Q e (a ⊗ₜ[k] (show X.X i from x))
      (b ⊗ₜ[k] (show X.X j from y)) = (a*b) ⊗ₜ[k] (show X.X n from op e x y) :=
  (literalBilinearFieldTensorRead21 (K:=K) (literalNativeRestrictedComposition21 (algebraMap k A₀) Q e)).property a b x y

#print axioms literalNativeRestrictedComposition21
#print axioms literalNativeFieldTensorMul21
#print axioms literalNativeFieldTensorMul_tmul21
end HigherReconstruction.PointRecovery.Morita.Z2
end
