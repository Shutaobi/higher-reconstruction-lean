import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassBridgePure21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatCohomology21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21
import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureReducedClass21

/-! Pure class comparison on the original Φ, with the two right-hand
factors applied in succession. The middle class is the literal 9321
quotient of J on the original cycle. No equality of large bundled maps
is needed or asserted. -/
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

theorem actualTransportedRightLiteralOnHJetFlat_directPure21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1)))
    (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) (n+1)) :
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
    let x := cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
      (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
    onH (D:=C) (E:=Y₁) Φ (n+1) x = ρ (e (L x)) := by
  intro D φ M hA hk flat ψ X C Q₁ D₁ Y₁ p Φ L e ρ x
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  letI : Module.Flat A₀ B₀ := flat
  let J : Chain (nativeCoefficientTensor21 B₀ D) D₁ :=
    Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let z₀ : cycles X (n+1) := DiagonalDGA.reduceCycle φ z
  let b₁ : B₀ := MvPowerSeries.C c
  let V := B₀ ⊗[A₀] M
  let W := DiagonalClasses.H D₁ (n+1)
  let y : V := b₁ ⊗ₜ[A₀] cls D (n+1) z
  let w : W := cls D₁ (n+1) (DiagonalClasses.onCycles J (n+1)
    (nativeCoefficientTensorCycles21 B₀ D (n+1) (b₁ ⊗ₜ[A₀] z)))
  have hΦ : onH (D:=C) (E:=Y₁) Φ (n+1) x = ρ w :=
    nativeCoefficientTensorPureReducedClass21 φ ψ D D₁ (n+1) J Φ c b₁ z
      (p.property (n+1) c z₀.val)
  have hL : L x = y :=
    actualTransportedRightLiteralJetClassBridge_pure21 (K:=K) hb Z r n m c z hA hk
  have he : e y = w :=
    Z2.literalNativeHomFlatCohomology_tmul_cls21 φ ψ Z.val Z.val n b₁ z
  have hEL : e (L x) = w := (congrArg (fun v : V => e v) hL).trans he
  exact hΦ.trans (congrArg (fun v : W => ρ v) hEL).symm

#print axioms actualTransportedRightLiteralOnHJetFlat_directPure21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
