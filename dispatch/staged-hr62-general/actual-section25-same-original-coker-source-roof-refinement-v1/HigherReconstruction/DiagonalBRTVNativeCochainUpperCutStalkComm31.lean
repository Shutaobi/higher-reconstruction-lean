import HigherReconstruction.DiagonalBRTVNativeCochainUpperCutExtend31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! Equality to the original stalk augmentation after the prescribed
zero extension. Only the given degree-zero read is needed; at every
other degree both maps land in the same zero stalk component. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower SYStalk
universe u
variable {R : Type u} [CommRing R]
variable {A B U : Cochain.{u,u} R} {L : ℤ}

private theorem actualNativeUpperCutStalk_chainExt31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem actualNativeCochainUpperCutExtend_stalkComm31 (M : Coh R)
    (J : ActualNativeCochainUpperCutCompare31 A B L)
    (f : Chain B U) (p : Chain U (StalkComplex.single M))
    (a : Chain A (StalkComplex.single M)) (b : Chain B (StalkComplex.single M))
    (hU : ∀ (i : ℤ), i ≤ L → Subsingleton (U.X i)) (hL : L ≤ 0)
    (hf : Chain.comp p f = b)
    (ha : ∀ x : A.X 0, b.app 0 (J.move 0 hL x) = a.app 0 x) :
    Chain.comp p (actualNativeCochainUpperCutExtend31 J f hU) = a := by
  apply actualNativeUpperCutStalk_chainExt31
  funext i
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    change p.app 0 ((actualNativeCochainUpperCutExtend31 J f hU).app 0 x) = a.app 0 x
    rw [actualNativeCochainUpperCutExtend_read31 J f hU 0 hL]
    exact (congrArg (fun g : Chain B (StalkComplex.single M) => g.app 0 (J.move 0 hL x)) hf).trans (ha x)
  · exact @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M i hi) _ _

#print axioms actualNativeCochainUpperCutExtend_stalkComm31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
