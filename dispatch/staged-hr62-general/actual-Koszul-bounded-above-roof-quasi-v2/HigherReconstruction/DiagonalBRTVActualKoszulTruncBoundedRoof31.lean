import HigherReconstruction.DiagonalBRTVActualKoszulTruncBoundedFactor31
import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuasi31

/-! A given true bounded-above strict K roof with one quasi leg to
a bounded complex has a true bounded strict K roof at any common
low cut. The incoming quasi assumption gives the required vanishing
below that cut. This does not assert that every abstract derived
morphism already has such a roof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
open FormalDiagonalHessian DiagonalTower DiagonalEnriched BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (X : NativeKoszulBoundedAbove31 F) {Y T : KoszulBounded31 F}
set_option maxRecDepth 4300

theorem proj_quasi_of_boundedLeg31 (f : X.ToBounded (Y:=Y)) (hq : Quasi f.val)
    {a : ℤ} (ha : a ≤ Y.base.lower) :
    Quasi (X.proj a) := by
  apply nativeGoodTruncProj_quasi31
  intro i hi x hx
  apply boundary_detect f.val hq x hx
  have hz : f.val.app i x = 0 := Y.base.outside_zero i (.inl (by omega)) _
  rw [hz]
  exact Submodule.zero_mem _

theorem factorChain_quasi31 (f : X.ToBounded (Y:=Y)) (hq : Quasi f.val)
    {a : ℤ} (ha : a ≤ Y.base.lower) :
    Quasi (X.factorChain31 f ha) where
  lift j y hy := by
    obtain ⟨x,hx,w,hw⟩ := hq.lift j y hy
    refine ⟨(X.proj a).app (j+1) x,?_,w,?_⟩
    · rw [(X.proj a).comm,hx,map_zero]
    · rw [factorChain_proj31]
      exact hw
  detect j y hy := by
    rintro ⟨w,hw⟩
    by_cases hj : a ≤ j+1
    · obtain ⟨x,hx,he⟩ := nativeGoodTruncProj_cycle_lift31 X.D hj y hy
      have he' : (X.proj a).app (j+1) x = y := he
      have hl : Y.base.cochain.d j w = f.val.app (j+1) x :=
        hw.trans ((congrArg ((X.factorChain31 f ha).app (j+1)) he'.symm).trans
          (X.factorChain_proj31 f ha (j+1) x))
      obtain ⟨z,hz⟩ := hq.detect j x hx ⟨w,hl⟩
      exact ⟨(X.proj a).app j z,((X.proj a).comm j z).trans
        ((congrArg ((X.proj a).app (j+1)) hz).trans he')⟩
    · have hj' : j+1 < a := by omega
      have hy0 : y = 0 := @Subsingleton.elim _ (nativeGoodTruncCochain_below31 X.D hj') y 0
      exact ⟨0,by rw [map_zero,hy0]⟩

theorem factorToBounded_quasi31 (f : X.ToBounded (Y:=Y)) (hq : Quasi f.val)
    {a : ℤ} (ha : a ≤ Y.base.lower) :
    (KoszulBounded31.quasi31 F) (X.factorToBounded31 f ha) :=
  X.factorChain_quasi31 f hq ha

theorem truncateBoundedAboveRoof31 (f : X.ToBounded (Y:=Y)) (hf : Quasi f.val)
    (g : X.ToBounded (Y:=T)) {a : ℤ} (ha : a ≤ Y.base.lower) (hb : a ≤ T.base.lower) :
    ∃ (l : X.trunc31 a ⟶ Y) (r : X.trunc31 a ⟶ T),
      (KoszulBounded31.quasi31 F) l ∧ Quasi (X.proj a) ∧
      (∀ i (x : X.D.X i), l.val.app i ((X.proj a).app i x) = f.val.app i x) ∧
      (∀ i (x : X.D.X i), r.val.app i ((X.proj a).app i x) = g.val.app i x) :=
  ⟨X.factorToBounded31 f ha,X.factorToBounded31 g hb,X.factorToBounded_quasi31 f hf ha,
    X.proj_quasi_of_boundedLeg31 f hf ha,X.factorChain_proj31 f ha,X.factorChain_proj31 g hb⟩

#print axioms proj_quasi_of_boundedLeg31
#print axioms factorChain_quasi31
#print axioms factorToBounded_quasi31
#print axioms truncateBoundedAboveRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
end
