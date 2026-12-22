import HigherReconstruction.DiagonalBRTVLiteralNativeEndZeroLinear21
import HigherReconstruction.DiagonalBRTVNativeCochainCoefficientTensor21

/-! The actual original unit on the literal native field tensor:
1 tensor the original degree-zero identity. Its differential is zero
for the existing 9130 cochain, without assuming a tensor-product algebra. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar op idP idP_closed)
open DiagonalTower (Cochain)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u v
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I

def literalNativeFieldTensorUnit21 (Q : Label F) :
    (nativeCoefficientTensor21 K (DiagonalTensor.forget (algebraMap k A₀)
      (literalNativeScalarEnd21 Q))).X 0 :=
  let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
  (1 : K) ⊗ₜ[k] (show X.X 0 from idP (castProbe Q))

theorem literalNativeFieldTensorUnit_closed21 (Q : Label F) :
    (nativeCoefficientTensor21 K (DiagonalTensor.forget (algebraMap k A₀)
      (literalNativeScalarEnd21 Q))).d 0 (literalNativeFieldTensorUnit21 (K:=K) Q) = 0 := by
  let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
  let id₀ : X.X 0 := idP (castProbe Q)
  have hz : X.d 0 id₀ = 0 := idP_closed (castProbe Q)
  change (X.d 0).baseChange K ((1 : K) ⊗ₜ[k] id₀) = 0
  rw [LinearMap.baseChange_tmul,hz,TensorProduct.tmul_zero]

#print axioms literalNativeFieldTensorUnit21
#print axioms literalNativeFieldTensorUnit_closed21
end HigherReconstruction.PointRecovery.Morita.Z2
end
