import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassAdditiveMapRead21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatCohomology21
import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedEndConstantReadIndex21

/-! One preimage under the original three right factors, on the already
recorded Z and in its prescribed signed degree. This uses the exact left
additive projection and does not identify the right map with H(Φ). -/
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

def actualTransportedRightLiteralJetFlatRightPreimageWitness21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1))) :=
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let M := DiagonalClasses.H D (n+1)
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  fun (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M)
      (flat : Module.Flat A₀ B₀) =>
    letI : Module.Flat A₀ B₀ := flat
    let Q : Z2.Label F := Z.val
    let S := Z2.literalNativeCompletedEndConstantReadIndex21 (K:=K) Q
    let C := nativeCoefficientTensor21 K (DiagonalTensor.forget φ D)
    let U := DiagonalClasses.H C (n+1)
    let V := B₀ ⊗[A₀] M
    let W := DiagonalClasses.H S.target (n+1)
    let T := DiagonalClasses.H (DiagonalTensor.forget S.targetScalar S.target) (n+1)
    let pL := actualTransportedRightLiteralJetClassAdditiveMapRead21 (K:=K) hb Z r n m hA hk
    let L := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
    let e : V ≃ₗ[B₀] W := Z2.literalNativeHomFlatCohomology21 φ S.targetScalar Q Q n
    let ρ : W ≃+ T := DiagonalDGA.reduceH S.targetScalar S.target (n+1)
    fun (y : T) =>
      let y₁ : W := ρ.symm y
      let t : V := e.symm y₁
      let x : U := L.symm t
      let hL : pL.val x = t := (pL.property x).trans (L.apply_symm_apply t)
      let he : e (pL.val x) = y₁ :=
        (congrArg (fun v : V => e v) hL).trans (e.apply_symm_apply y₁)
      let hy : ρ (e (pL.val x)) = y :=
        (congrArg (fun w : W => ρ w) he).trans (ρ.apply_symm_apply y)
      (⟨x, hy⟩ : { x : U // ρ (e (pL.val x)) = y })

#print axioms actualTransportedRightLiteralJetFlatRightPreimageWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
