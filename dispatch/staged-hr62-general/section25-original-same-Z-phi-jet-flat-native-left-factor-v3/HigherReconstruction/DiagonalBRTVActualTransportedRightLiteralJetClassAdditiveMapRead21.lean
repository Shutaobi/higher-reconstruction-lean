import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassBridge21

/-! The original 9347 left factor on exactly its own raw cohomology
carrier. Check the additive projection and its evaluation here, before
bringing in the separately indexed completed target or Φ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralJetClassAdditiveMapRead21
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
    ∀ (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M),
    let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
    let U := DiagonalClasses.H C (n+1)
    let V := B₀ ⊗[A₀] M
    let L := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
    { ℓ : U →+ V // ∀ x : U, ℓ x = L x } :=
  fun hA hk =>
    let L := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
    ⟨L.toAddMonoidHom, fun _ => rfl⟩

#print axioms actualTransportedRightLiteralJetClassAdditiveMapRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
