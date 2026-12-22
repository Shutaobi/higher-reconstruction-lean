import HigherReconstruction.DiagonalBRTVOriginalCompletedConstantSeries21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomCoefficientTensorChain21

/-! Name the exact dependent raw read type independently of an
inhabitant. The diagonal instance uses the original 9241 type; here
both printed labels are allowed to be distinct. No chain is supplied. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain Chain)
open scoped TensorProduct
universe u
variable {k K A B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing A] [CommRing B] [Algebra A B]

abbrev NativeCoefficientTensorExactConstantPackage21
    (φ : k →+* A) (ψ : K →+* B) (D : Cochain.{u,u} A) (E : Cochain.{u,u} B)
    (J : Chain (nativeCoefficientTensor21 B D) E) (constant : K → B) : Type u :=
  { Φ : Chain (nativeCoefficientTensor21 K (DiagonalTensor.forget φ D))
      (DiagonalTensor.forget ψ E) //
    ∀ (i : ℤ) (a : K) (x : (DiagonalTensor.forget φ D).X i),
      Φ.app i (a ⊗ₜ[k] x) = J.app i ((constant a) ⊗ₜ[A] (show D.X i from x)) }

#print axioms NativeCoefficientTensorExactConstantPackage21
end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21

namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H)
open DiagonalEnriched.NativeCoefficientTensor21
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def literalNativeCompletedConstantTensorReadType21 (Q T : Label F) : Type u :=
  letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let D := H (castProbe Q) (castProbe T)
  let J := literalNativeHomCoefficientTensorChain21 φ ψ Q T
  let c₀ : K → B₀ := originalCompletedConstantSeries21 K I
  NativeCoefficientTensorExactConstantPackage21 (A:=A₀) (B:=B₀) φ ψ D _ J c₀

#print axioms literalNativeCompletedConstantTensorReadType21
end HigherReconstruction.PointRecovery.Morita.Z2
end
