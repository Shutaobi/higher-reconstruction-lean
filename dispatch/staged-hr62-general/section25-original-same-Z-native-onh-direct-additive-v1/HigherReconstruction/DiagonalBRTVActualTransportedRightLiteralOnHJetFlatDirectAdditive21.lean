import HigherReconstruction.DiagonalBRTVNativeAddMonoidFactorProjection21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldTensorCohomAdditiveExt21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralOnHJetFlatDirectPure21

/-! Extend the identical pure class comparison by original scalar-closed
generator extensionality; the reference is three successive additive
homomorphisms on the same native cohomology carriers. No bundled outer
equivalence or original R₀ equality is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Cochain Chain Quasi)
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles cls onH)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralOnHJetFlat_directAdditive21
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
    ∀ (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M)
      (flat : Module.Flat A₀ B₀),
    letI : Module.Flat A₀ B₀ := flat
    let ψ := algebraMap K B₀
    let X := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K X
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let Y₁ := DiagonalTensor.forget ψ D₁
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    let Φ : Chain C Y₁ := p.val
    let L : DiagonalClasses.H C (n+1) ≃+ (B₀ ⊗[A₀] M) :=
      actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
    let e : (B₀ ⊗[A₀] M) ≃ₗ[B₀] DiagonalClasses.H D₁ (n+1) :=
      Z2.literalNativeHomFlatCohomology21 φ ψ Z.val Z.val n
    let ρ : DiagonalClasses.H D₁ (n+1) ≃+ DiagonalClasses.H Y₁ (n+1) :=
      DiagonalDGA.reduceH ψ D₁ (n+1)
    let f := (onH (D:=C) (E:=Y₁) Φ (n+1)).toAddMonoidHom
    let G₁ := ρ.toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom
    let G := G₁.comp L.toAddMonoidHom
    f = G := by
  intro D φ M hA hk flat ψ X C Q₁ D₁ Y₁ p Φ L e ρ f G₁ G
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  letI : Module.Flat A₀ B₀ := flat
  let U := DiagonalClasses.H C (n+1)
  have readF (x : U) : f x = onH (D:=C) (E:=Y₁) Φ (n+1) x := rfl
  have readG (x : U) : G x = ρ (e (L x)) :=
    (show G x = G₁ (L x) from rfl).trans
      (DiagonalClasses.addMonoidHom_comp_apply_of_read21 e.toAddEquiv ρ
        (LinearEquiv.coe_addEquiv_apply e (L x)))
  refine actualTransportedRightLiteralFieldTensorCohomAdditiveExt21 (K:=K) hb Z n f G ?_
  intro c z
  let x : U := cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
    (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
  have hp : onH (D:=C) (E:=Y₁) Φ (n+1) x = ρ (e (L x)) :=
    actualTransportedRightLiteralOnHJetFlat_directPure21 (K:=K) hb Z r n m c z hA hk flat
  exact (readF x).trans (hp.trans (readG x).symm)

#print axioms actualTransportedRightLiteralOnHJetFlat_directAdditive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
