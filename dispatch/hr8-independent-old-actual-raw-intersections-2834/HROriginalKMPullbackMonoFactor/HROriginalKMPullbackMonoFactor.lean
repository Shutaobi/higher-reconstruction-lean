import Mathlib.AlgebraicGeometry.Gluing

/-! If the literal second leg of a pullback factors through a
monomorphism, the same object is the pullback over the corresponding
composite second target. All test objects and arrows are arbitrary. -/
open CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackMonoFactor
universe u v
variable {C : Type u} [Category.{v} C]

theorem pullback_of_mono_factor_snd {P X Y D A : C}
    {l : P ⟶ X} {r : P ⟶ Y} {i : Y ⟶ D} [Mono i]
    {a : X ⟶ A} {b : D ⟶ A} (p : IsPullback l (r ≫ i) a b) :
    IsPullback l r a (i ≫ b) := by
  have w : l ≫ a = r ≫ i ≫ b := by simpa only [Category.assoc] using p.w
  let h (s : PullbackCone a (i ≫ b)) : s.fst ≫ a = (s.snd ≫ i) ≫ b :=
    s.condition.trans (Category.assoc _ _ _).symm
  let m (s : PullbackCone a (i ≫ b)) : s.pt ⟶ P := p.lift s.fst (s.snd ≫ i) (h s)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w m ?_ ?_ ?_⟩⟩
  · intro s
    exact p.lift_fst _ _ _
  · intro s
    apply (cancel_mono i).mp
    rw [Category.assoc]
    exact p.lift_snd _ _ _
  · intro s q hl hr
    apply p.hom_ext
    · rw [hl]
      exact (p.lift_fst _ _ _).symm
    · rw [← Category.assoc, hr]
      exact (p.lift_snd _ _ _).symm

#print axioms pullback_of_mono_factor_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackMonoFactor
