import HigherReconstruction.DiagonalBRTVNativeRawCoverChainKernel31
import HigherReconstruction.DiagonalBRTVNativeRawIdentityFiberCover31
import HigherReconstruction.DiagonalBRTVNativeRawCoverLiftGlobal31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutTermProjective31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutAugCover31

/-! Two lifts of the same original uncut augmentation through the
same native stalk denominator differ by an actual degree-minus-one
homotopy in its kernel. Use the first projection of the original
identity fiber and the already constructed raw Cover recursion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem actualLiteralFreeSourceUncutLift_relativeHomotopy31
    (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)
    {U : BoundedCoh R} (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0))
    (hp : (quasiIso R) p)
    (l m : Chain (actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial))
      U.cochain)
    (hl : Chain.comp
      (show Chain U.cochain (StalkComplex.single (actualLiteralConnectingCokerAt31 s Q initial 0)) from p)
      l = actualLiteralFreeSourceUncutAug31 s Q a initial)
    (hm : Chain.comp
      (show Chain U.cochain (StalkComplex.single (actualLiteralConnectingCokerAt31 s Q initial 0)) from p)
      m = actualLiteralFreeSourceUncutAug31 s Q a initial) :
    let P₀ := actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial)
    let N := actualLiteralConnectingCokerAt31 s Q initial 0
    let f : Chain U.cochain (StalkComplex.single N) := p
    ∃ H : ∀ n : ℤ, P₀.X (n + 1) →ₗ[R] U.cochain.X n,
      (∀ (n : ℤ) (x : P₀.X (n + 1)), f.app n (H n x) = 0) ∧
      ∀ (n : ℤ) (x : P₀.X (n + 1)),
        l.app (n + 1) x - m.app (n + 1) x =
          U.cochain.d n (H n x) + H (n + 1) (P₀.d (n + 1) x) := by
  intro P₀ N f
  have hf : Cover f := actualNativeQuasiToStalk_cover31 N f hp
  let D := nativeRawChainKernel31 f
  let g : Chain P₀ D := nativeRawDifferenceInChainKernel31 f l m (hl.trans hm.symm)
  let T := DiagonalTower.tail P₀
  let B := DiagonalTower.tail D
  let A := fiber (Chain.id D)
  let p₀ : Chain A B := nativeRawIdentityFiberProjection31 D
  let t : Chain T B := nativeRawTailChain31 g
  have hc : Cover p₀ :=
    nativeRawIdentityFiberProjection_cover31 D (nativeRawChainKernel_acyclic31 f hf)
  obtain ⟨hAbove,hProj⟩ := actualLiteralFreeSourceUncut_boundedAboveProjective31 s Q a initial
  have hTproj (j : ℤ) : Module.Projective R (T.X j) := hProj (j + 1)
  have hThigh (j : ℤ) (hj : (-1 : ℤ) < j) : Subsingleton (T.X j) :=
    hAbove (j + 1) (by omega)
  let e₁ : T.X ((-1 : ℤ) + 1) →ₗ[R] A.X ((-1 : ℤ) + 1) := 0
  let e₂ : T.X ((-1 : ℤ) + 1 + 1) →ₗ[R] A.X ((-1 : ℤ) + 1 + 1) := 0
  have h₁ (x : T.X ((-1 : ℤ) + 1)) : p₀.app (-1 + 1) (e₁ x) = t.app (-1 + 1) x := by
    have hx : x = 0 := @Subsingleton.elim _
      (hThigh ((-1 : ℤ) + 1) (by decide)) x 0
    simp only [hx,map_zero]
  have hd₁ (x : T.X ((-1 : ℤ) + 1)) :
      A.d (-1 + 1) (e₁ x) = e₂ (T.d (-1 + 1) x) := by
    simp only [e₁,e₂,LinearMap.zero_apply,map_zero]
  obtain ⟨e₀,he₀,hd₀⟩ :=
    projectiveChainLiftThroughCover_descendRow31 p₀ hc t (-1) (hTproj (-1)) e₁ e₂ h₁ hd₁
  let top : RawCoverLiftCell31 p₀ t (-1) := ⟨e₀,e₁,he₀,hd₀⟩
  obtain ⟨w,hw,_⟩ := actualRawProjectiveUpperCoverLift31 hc hTproj top hThigh
  obtain ⟨K,hK⟩ := nativeRawIdentityFiber_readNullRows31 g w hw
  let H (n : ℤ) : P₀.X (n + 1) →ₗ[R] U.cochain.X n :=
    (LinearMap.ker (f.app n)).subtype.comp (K n)
  refine ⟨H,?_,?_⟩
  · intro n x
    change f.app n (K n x).val = 0
    exact LinearMap.mem_ker.mp (K n x).property
  · intro n x
    have hread : (g.app (n + 1) x).val = l.app (n + 1) x - m.app (n + 1) x :=
      nativeRawDifferenceInChainKernel_read31 f l m (hl.trans hm.symm) (n + 1) x
    have hrow : (g.app (n + 1) x).val =
        U.cochain.d n (H n x) + H (n + 1) (P₀.d (n + 1) x) :=
      congrArg (fun y : D.X (n + 1) => y.val) (hK n x)
    exact hread.symm.trans hrow

#print axioms actualLiteralFreeSourceUncutLift_relativeHomotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
