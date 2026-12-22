import HigherReconstruction.DiagonalBRTVActualKoszulBoundedAboveTrunc31

/-! A true K-linear chain map from a finite-term bounded-above
strict K-module into a bounded one factors through a sufficiently
low actual good truncation. This is a simultaneous-roof
ingredient; no existence or equality of derived roofs is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (X : NativeKoszulBoundedAbove31 F) {Y : KoszulBounded31 F}
set_option maxRecDepth 4300

abbrev ToBounded :=
  {f : Chain X.D Y.base.cochain //
    ∀ i (x : X.D.X i), f.app (target i (-1)) (X.h i x) = Y.action.h i (f.app i x)}

private theorem factor_killsIncoming31 (f : X.ToBounded (Y:=Y)) {i j : ℤ} (e : j+1=i)
    (hi : i ≤ Y.base.lower) (x : X.D.X j) :
    f.val.app i (nativeGoodTruncDInto31 X.D e x) = 0 := by
  subst i
  change f.val.app (j+1) (X.D.d j x) = 0
  have hz : f.val.app j x = 0 := Y.base.outside_zero j (.inl (by omega)) _
  rw [← f.val.comm j x,hz,map_zero]

theorem factor_killsIdeal31 (f : X.ToBounded (Y:=Y)) {a i : ℤ} (ha : a ≤ Y.base.lower)
    {x : X.D.X i} (hx : x ∈ nativeGoodTruncIdeal31 X.D a i) :
    f.val.app i x = 0 := by
  by_cases hl : i < a
  · exact Y.base.outside_zero i (.inl (by omega)) _
  by_cases he : i = a
  · rw [nativeGoodTruncIdeal31,if_neg hl,if_pos he] at hx
    obtain ⟨z,hz⟩ := hx
    rw [← hz]
    exact X.factor_killsIncoming31 f _ (by omega) z
  · rw [nativeGoodTruncIdeal31,if_neg hl,if_neg he,Submodule.mem_bot] at hx
    rw [hx,map_zero]

def factorChain31 (f : X.ToBounded (Y:=Y)) {a : ℤ} (ha : a ≤ Y.base.lower) :
    Chain (X.truncBase a).cochain Y.base.cochain where
  app i := (nativeGoodTruncIdeal31 X.D a i).liftQ (f.val.app i)
    (fun _ hx => X.factor_killsIdeal31 f ha hx)
  comm i z := by
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
    exact f.val.comm i x

theorem factorChain_proj31 (f : X.ToBounded (Y:=Y)) {a : ℤ} (ha : a ≤ Y.base.lower)
    (i : ℤ) (x : X.D.X i) :
    (X.factorChain31 f ha).app i ((X.proj a).app i x) = f.val.app i x := rfl

def factorToBounded31 (f : X.ToBounded (Y:=Y)) {a : ℤ} (ha : a ≤ Y.base.lower) :
    X.trunc31 a ⟶ Y :=
  ⟨X.factorChain31 f ha,by
    intro i z
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
    change (X.factorChain31 f ha).app (target i (-1))
        (X.truncH a i ((X.proj a).app i x)) =
      Y.action.h i ((X.factorChain31 f ha).app i ((X.proj a).app i x))
    rw [truncH_proj,factorChain_proj31,factorChain_proj31]
    exact f.property i x⟩

theorem factorToBounded_unique31 {a : ℤ} (f g : X.trunc31 a ⟶ Y)
    (h : ∀ i (x : X.D.X i), f.val.app i ((X.proj a).app i x) =
      g.val.app i ((X.proj a).app i x)) : f = g := by
  apply KoszulBounded31.hom_ext31
  intro i z
  obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
  exact h i x

#print axioms factor_killsIdeal31
#print axioms factorChain_proj31
#print axioms factorToBounded31
#print axioms factorToBounded_unique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
end
