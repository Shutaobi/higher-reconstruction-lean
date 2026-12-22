import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetFlatAddEquivPure21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldTensorCohomAdditiveExt21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21
import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureReducedClass21

/-! The cohomology map of the actual chain Φ is the same-Z reference additive
equivalence. Apply the typed representative calculation directly to the
actual Φ and the actual literal j_B on each generator. The generator span
is over K, but no K-linearity of the jet equivalence β is presumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Cochain Chain)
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
    let ψ := algebraMap K B₀
    let X := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K X
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let Y := DiagonalTensor.forget ψ D₁
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    let Φ : Chain C Y := p.val
    let f : DiagonalClasses.H C (n+1) →+ DiagonalClasses.H Y (n+1) :=
      (onH (D:=C) (E:=Y) Φ (n+1)).toAddMonoidHom
    f = (actualTransportedRightLiteralJetFlatAddEquiv21 (K:=K) hb Z r n m hA hk flat).toAddMonoidHom := by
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
  let Y := DiagonalTensor.forget ψ D₁
  let J : Chain (nativeCoefficientTensor21 B₀ D) D₁ :=
    Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let Φ : Chain C Y := p.val
  let f : DiagonalClasses.H C (n+1) →+ DiagonalClasses.H Y (n+1) :=
    (onH (D:=C) (E:=Y) Φ (n+1)).toAddMonoidHom
  let G : DiagonalClasses.H C (n+1) ≃+ DiagonalClasses.H Y (n+1) :=
    actualTransportedRightLiteralJetFlatAddEquiv21 (K:=K) hb Z r n m hA hk flat
  refine actualTransportedRightLiteralFieldTensorCohomAdditiveExt21 (K:=K) hb Z n
    f G.toAddMonoidHom ?_
  intro c z
  let z₀ : cycles X (n+1) := DiagonalDGA.reduceCycle φ z
  let b₀ : B₀ := MvPowerSeries.C c
  have hΦ := nativeCoefficientTensorPureReducedClass21 φ ψ D D₁ (n+1) J Φ c b₀ z
    (p.property (n+1) c z₀.val)
  have hG := actualTransportedRightLiteralJetFlatAddEquiv_pure21 (K:=K) hb Z r n m c z hA hk flat
  have he := Z2.literalNativeHomFlatCohomology_tmul_cls21 φ ψ Z.val Z.val n b₀ z
  let ρ : DiagonalClasses.H D₁ (n+1) ≃+ DiagonalClasses.H Y (n+1) :=
    DiagonalDGA.reduceH ψ D₁ (n+1)
  exact hΦ.trans ((congrArg (fun q : DiagonalClasses.H D₁ (n+1) => ρ q) he).symm.trans hG.symm)

#print axioms actualTransportedRightLiteralOnHJetFlat21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
