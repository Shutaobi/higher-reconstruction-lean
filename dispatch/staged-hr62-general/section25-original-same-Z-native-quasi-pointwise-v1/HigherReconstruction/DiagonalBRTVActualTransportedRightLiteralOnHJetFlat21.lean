import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassBridgePure21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatReducedClassEquiv21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldTensorCohomAdditiveExt21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21
import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureReducedClass21

/-! Pointwise equality for the *actual* original coefficient chain on
the same Z. The composite of the two strict reference factors is used as
a function; its local additive law suffices for the checked generator
extensionality. No bundled outer AddEquiv is constructed. -/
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

theorem actualTransportedRightLiteralOnHJetFlat21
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
    let R₀ : (B₀ ⊗[A₀] M) ≃+ DiagonalClasses.H Y₁ (n+1) :=
      Z2.literalNativeHomFlatReducedClassEquiv21 φ ψ Z.val Z.val n
    ∀ x : DiagonalClasses.H C (n+1), onH (D:=C) (E:=Y₁) Φ (n+1) x = R₀ (L x) := by
  let D : Cochain A₀ := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let M := DiagonalClasses.H D (n+1)
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  refine fun hA hk flat => ?_
  letI : Module.Flat A₀ B₀ := flat
  let ψ := algebraMap K B₀
  let X := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K X
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let D₁ : Cochain B₀ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let Y₁ := DiagonalTensor.forget ψ D₁
  let J : Chain (nativeCoefficientTensor21 B₀ D) D₁ :=
    Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let Φ : Chain C Y₁ := p.val
  let U := DiagonalClasses.H C (n+1)
  let V := B₀ ⊗[A₀] M
  let T := DiagonalClasses.H Y₁ (n+1)
  let L : U ≃+ V := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
  let R₀ : V ≃+ T := Z2.literalNativeHomFlatReducedClassEquiv21 φ ψ Z.val Z.val n
  let f : U →+ T := (onH (D:=C) (E:=Y₁) Φ (n+1)).toAddMonoidHom
  let G : U →+ T :=
    { toFun := fun x => R₀ (L x)
      map_zero' := (congrArg (fun w : V => R₀ w) L.map_zero).trans R₀.map_zero
      map_add' := fun x y =>
        (congrArg (fun w : V => R₀ w) (L.map_add x y)).trans (R₀.map_add (L x) (L y)) }
  have hEq : f = G := by
    refine actualTransportedRightLiteralFieldTensorCohomAdditiveExt21 (K:=K) hb Z n f G ?_
    intro c z
    let z₀ : cycles X (n+1) := DiagonalDGA.reduceCycle φ z
    let b₁ : B₀ := MvPowerSeries.C c
    have hΦ := nativeCoefficientTensorPureReducedClass21 φ ψ D D₁ (n+1) J Φ c b₁ z
      (p.property (n+1) c z₀.val)
    have hL := actualTransportedRightLiteralJetClassBridge_pure21 (K:=K) hb Z r n m c z hA hk
    have he := Z2.literalNativeHomFlatCohomology_tmul_cls21 φ ψ Z.val Z.val n b₁ z
    let ρ : DiagonalClasses.H D₁ (n+1) ≃+ T := DiagonalDGA.reduceH ψ D₁ (n+1)
    have hR := congrArg (fun q : DiagonalClasses.H D₁ (n+1) => ρ q) he
    have hRL := congrArg (fun w : V => R₀ w) hL
    exact hΦ.trans (hR.symm.trans hRL.symm)
  intro x
  exact DFunLike.congr_fun hEq x

#print axioms actualTransportedRightLiteralOnHJetFlat21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
