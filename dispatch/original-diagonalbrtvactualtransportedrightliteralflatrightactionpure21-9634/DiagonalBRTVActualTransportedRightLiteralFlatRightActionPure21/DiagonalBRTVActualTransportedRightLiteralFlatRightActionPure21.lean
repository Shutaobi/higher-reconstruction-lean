import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassBridgePure21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatCohomology21

/-! Actual right factor on one pure class in the same recorded Z.
Keep the result in the unreduced completed cohomology, before reduceH
and Φ enter. The inferred PLift holds the exact quotient action proof,
so no expanded comparison equality is repeated in the signature. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles)
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralFlatRightActionPureWitness21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1)))
    (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) (n+1)) :=
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let M := DiagonalClasses.H D (n+1)
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  fun (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M)
      (flat : Module.Flat A₀ B₀) =>
    letI : Module.Flat A₀ B₀ := flat
    let ψ := algebraMap K B₀
    let e := Z2.literalNativeHomFlatCohomology21 φ ψ Z.val Z.val n
    let b₁ : B₀ := MvPowerSeries.C c
    let hL := actualTransportedRightLiteralJetClassBridge_pure21 (K:=K) hb Z r n m c z hA hk
    let he := Z2.literalNativeHomFlatCohomology_tmul_cls21 φ ψ Z.val Z.val n b₁ z
    PLift.up ((congrArg (fun v : B₀ ⊗[A₀] M => e v) hL).trans he)

#print axioms actualTransportedRightLiteralFlatRightActionPureWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
