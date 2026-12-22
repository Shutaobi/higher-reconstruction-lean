import HigherReconstruction.DiagonalBRTVNativeProjectiveCoverLiftRow31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutAugCover31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! Start the raw descent at degree zero of the actual uncut periodic
augmentation into the original Coker. The supplied denominator is
the same native stalk roof; its source may have positive terms. The
uncut source is not a bounded cochain object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem actualLiteralFreeSourceUncutLift_topRow31
    (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)
    {U : BoundedCoh R} (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0))
    (hp : (quasiIso R) p) :
    let P₀ := actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial)
    let N := actualLiteralConnectingCokerAt31 s Q initial 0
    let f : Chain U.cochain (StalkComplex.single N) := p
    ∃ e₀ : P₀.X 0 →ₗ[R] U.cochain.X 0,
      (∀ x, f.app 0 (e₀ x) = (actualLiteralFreeSourceUncutAug31 s Q a initial).app 0 x) ∧
      (∀ x, U.cochain.d 0 (e₀ x) = 0) := by
  intro P₀ N f
  let T := actualLiteralFreeSourceRows31 s Q a initial
  let g : Chain P₀ (StalkComplex.single N) := actualLiteralFreeSourceUncutAug31 s Q a initial
  have hf : Cover f := actualNativeQuasiToStalk_cover31 N f hp
  have hP : Module.Projective R (P₀.X 0) := actualLiteralFreeSliceAt_projective31 s Q initial 0
  let e₁ : P₀.X ((0 : ℤ) + 1) →ₗ[R] U.cochain.X ((0 : ℤ) + 1) := 0
  let e₂ : P₀.X ((0 : ℤ) + 1 + 1) →ₗ[R] U.cochain.X ((0 : ℤ) + 1 + 1) := 0
  have h₁ (x : P₀.X ((0 : ℤ) + 1)) : f.app (0 + 1) (e₁ x) = g.app (0 + 1) x := by
    have hx : x = 0 := @Subsingleton.elim _
      (actualNativeNegativeNatCochain_posSubsingleton31 T ((0 : ℤ) + 1) (by decide)) x 0
    simp only [hx,map_zero]
  have hd₁ (x : P₀.X ((0 : ℤ) + 1)) :
      U.cochain.d (0 + 1) (e₁ x) = e₂ (P₀.d (0 + 1) x) := by
    simp only [e₁,e₂,LinearMap.zero_apply,map_zero]
  obtain ⟨e₀,he,hd⟩ := projectiveChainLiftThroughCover_descendRow31 f hf g 0 hP e₁ e₂ h₁ hd₁
  refine ⟨e₀,he,fun x => ?_⟩
  simpa only [e₁,LinearMap.zero_apply] using hd x

#print axioms actualLiteralFreeSourceUncutLift_topRow31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
