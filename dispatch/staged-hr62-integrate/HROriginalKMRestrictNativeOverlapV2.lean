import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! An exact common overlap remains the same when both chart
immersions are restricted to subcharts already containing it. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRestrictNativeOverlap

universe u v
variable {C : Type u} [Category.{v} C]
variable {P X Y Z X' Y' : C}
variable {a : P ⟶ X} {b : P ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z}
variable (h : IsPullback a b j k)
variable (a' : P ⟶ X') (b' : P ⟶ Y') (i : X' ⟶ X) (l : Y' ⟶ Y)
variable [Mono i] [Mono l]
variable (ha : a' ≫ i = a) (hb : b' ≫ l = b)

omit [Mono i] [Mono l] in
include h ha hb in
theorem exactOverlapRestricted_square : a' ≫ (i ≫ j) = b' ≫ (l ≫ k) := by
  rw [← Category.assoc, ← Category.assoc, ha, hb, h.w]

def exactOverlapRestrictedLift (D : PullbackCone (i ≫ j) (l ≫ k)) : D.pt ⟶ P :=
  h.lift (D.fst ≫ i) (D.snd ≫ l) (by simpa only [Category.assoc] using D.condition)

omit [Mono l] in
include ha in
theorem exactOverlapRestrictedLift_fst (D : PullbackCone (i ≫ j) (l ≫ k)) :
    exactOverlapRestrictedLift h i l D ≫ a' = D.fst := by
  apply (cancel_mono i).mp
  rw [Category.assoc, ha]
  exact h.lift_fst _ _ _

omit [Mono i] in
include hb in
theorem exactOverlapRestrictedLift_snd (D : PullbackCone (i ≫ j) (l ≫ k)) :
    exactOverlapRestrictedLift h i l D ≫ b' = D.snd := by
  apply (cancel_mono l).mp
  rw [Category.assoc, hb]
  exact h.lift_snd _ _ _

include h ha hb in
theorem exactOverlapRestricted : IsPullback a' b' (i ≫ j) (l ≫ k) := by
  let w := exactOverlapRestricted_square h a' b' i l ha hb
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk w (exactOverlapRestrictedLift h i l)
    (exactOverlapRestrictedLift_fst h a' i l ha) (exactOverlapRestrictedLift_snd h b' i l hb) ?_
  intro D m hm₁ hm₂
  apply h.hom_ext
  · calc
      m ≫ a = m ≫ (a' ≫ i) := congrArg (fun z => m ≫ z) ha.symm
      _ = D.fst ≫ i := by rw [← Category.assoc, hm₁]
      _ = exactOverlapRestrictedLift h i l D ≫ a := (h.lift_fst _ _ _).symm
  · calc
      m ≫ b = m ≫ (b' ≫ l) := congrArg (fun z => m ≫ z) hb.symm
      _ = D.snd ≫ l := by rw [← Category.assoc, hm₂]
      _ = exactOverlapRestrictedLift h i l D ≫ b := (h.lift_snd _ _ _).symm

#print axioms exactOverlapRestricted

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRestrictNativeOverlap
