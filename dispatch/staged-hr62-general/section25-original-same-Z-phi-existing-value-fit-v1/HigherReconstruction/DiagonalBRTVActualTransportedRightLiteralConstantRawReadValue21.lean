import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21

/-! Name just the raw result type of the already checked diagonal
chain and check that very value against it. No cohomology application
or replacement assignment to the chain is made. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H)
open DiagonalTower (Chain)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

abbrev literalNativeCompletedEndRawReadType21 (Q : Label F) : Type u :=
  letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let D := literalNativeScalarEnd21 Q
  let Q₁ := literalEntryCoeffLabel21 (algebraMap A₀ B₀) Q
  let D₁ := H (castProbe Q₁) (castProbe Q₁)
  let X := DiagonalTensor.forget φ D
  let Y := DiagonalTensor.forget ψ D₁
  let J := literalNativeHomCoefficientTensorChain21 φ ψ Q Q
  { Φ : Chain (nativeCoefficientTensor21 K X) Y //
    ∀ (j : ℤ) (c : K) (x : X.X j),
      Φ.app j (c ⊗ₜ[k] x) =
        J.app j ((MvPowerSeries.C c : B₀) ⊗ₜ[A₀] (show D.X j from x)) }

#print axioms literalNativeCompletedEndRawReadType21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}

def actualTransportedRightLiteralConstantRawReadValue21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :
    Z2.literalNativeCompletedEndRawReadType21 (K:=K) (show Z2.Label F from Z.val) :=
  actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z

#print axioms actualTransportedRightLiteralConstantRawReadValue21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
