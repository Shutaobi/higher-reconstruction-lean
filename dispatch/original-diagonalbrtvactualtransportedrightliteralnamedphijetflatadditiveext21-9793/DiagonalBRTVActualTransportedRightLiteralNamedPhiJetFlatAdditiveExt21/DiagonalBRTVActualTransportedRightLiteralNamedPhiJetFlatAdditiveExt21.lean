import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralNamedPhiJetFlatPureComparison21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralNamedPhiChainProjection21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldTensorCohomAdditiveExt21
import HigherReconstruction.DiagonalBRTVNativeAddMonoidFactorProjection21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralJetClassAdditiveMapRead21

/-! The two original additive maps agree by the already proved
pure-cycle criterion at the recorded Z. Keep the actual scalar and
cycle casts visible on the generator, and keep the three additive
factors separate. No quasi-isomorphism conclusion is made here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalTower (Chain)
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles cls onH)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralNamedPhiJetFlatAdditiveWitness21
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
    let X := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K X
    let Y := DiagonalTensor.forget S.targetScalar S.target
    let p₀ : NativeCoefficientTensorConstantReadIndexPackage21 S :=
      Eq.mpr (Z2.literalNativeCompletedEndConstantReadIndexPackage_eq21 (K:=K) Q)
        (actualTransportedRightLiteralConstantNamedReadValue21 (K:=K) hb Z)
    let Φ : Chain C Y := (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
    let hΦ : p₀.val = Φ := @PLift.down _
      (actualTransportedRightLiteralNamedPhiChainProjectionWitness21 (K:=K) hb Z)
    let U := DiagonalClasses.H C (n+1)
    let V := B₀ ⊗[A₀] M
    let W := DiagonalClasses.H S.target (n+1)
    let T := DiagonalClasses.H Y (n+1)
    let pL := actualTransportedRightLiteralJetClassAdditiveMapRead21 (K:=K) hb Z r n m hA hk
    let e : V ≃ₗ[B₀] W := Z2.literalNativeHomFlatCohomology21 φ S.targetScalar Q Q n
    let ρ : W ≃+ T := DiagonalDGA.reduceH S.targetScalar S.target (n+1)
    let f : U →+ T := (onH Φ (n+1)).toAddMonoidHom
    let ℓ : U →+ V := pL.val
    let eAdd : V →+ W := e.toAddEquiv.toAddMonoidHom
    let ρAdd : W →+ T := ρ.toAddMonoidHom
    let G₁ : V →+ T := AddMonoidHom.comp ρAdd eAdd
    let G : U →+ T := AddMonoidHom.comp G₁ ℓ
    let gen (c : K) (z : cycles D (n+1)) : DiagonalClasses.H C (n+1) :=
      cls C (n+1) (nativeCoefficientTensorCycles21 K X (n+1)
        (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
    PLift.up ((actualTransportedRightLiteralFieldTensorCohomAdditiveExt21
      (K:=K) hb Z n f G) (fun c z =>
        let hCarrier : (↥(cycles S.source (n+1)) : Type u) =
            (↥(cycles D (n+1)) : Type u) :=
          congrArg (fun U : Submodule A₀ (S.source.X (n+1)) => (↥U : Type u))
            (Z2.literalNativeCompletedEndConstantReadIndexCycles_eq21 (K:=K) Q (n+1))
        let z₀ : cycles S.source (n+1) := Eq.mpr hCarrier z
        let zRaw : cycles D (n+1) := z₀
        let x := gen c z
        let hx : x = gen c zRaw := congrArg (gen c) (show z = zRaw from rfl)
        let hf := congrArg (fun p : Chain C Y => onH p (n+1) x) hΦ.symm
        let hfx := congrArg (fun y : DiagonalClasses.H C (n+1) => onH p₀.val (n+1) y) hx
        let hp := @PLift.down _ (actualTransportedRightLiteralNamedPhiJetFlatPureComparisonWitness21
          (K:=K) hb Z r n m c z hA hk flat)
        let hg₀ : G x = ρ (e (ℓ x)) :=
          (show G x = G₁ (ℓ x) from rfl).trans
            (DiagonalClasses.addMonoidHom_comp_apply_of_read21 e.toAddEquiv ρ
              (LinearEquiv.coe_addEquiv_apply e (ℓ x)))
        let hg₁ := congrArg (fun y : V => ρ (e y)) (pL.property x)
        let hg := Eq.trans hg₀ hg₁
        Eq.trans hf (Eq.trans hfx (Eq.trans hp (Eq.symm hg)))))

#print axioms actualTransportedRightLiteralNamedPhiJetFlatAdditiveWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
