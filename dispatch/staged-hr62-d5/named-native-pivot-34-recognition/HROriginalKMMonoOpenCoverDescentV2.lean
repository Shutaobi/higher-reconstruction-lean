import HROriginalKMOffOpenIdentityGlue

/-! Descent of actual scheme maps through a fixed monomorphism, from
the genuine open-cover overlap maps. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoOpenCoverDescent
universe u v
variable {X Z A : Scheme.{u}} (C : Scheme.OpenCover.{v} X)
variable (f : X ⟶ A) (j : Z ⟶ A) [Mono j]
variable (m : ∀ a, C.X a ⟶ Z) (hm : ∀ a, m a ≫ j = C.f a ≫ f)

include hm in
private theorem monoOpenCoverDescent_overlap (a b : C.I₀) :
    pullback.fst (C.f a) (C.f b) ≫ m a = pullback.snd (C.f a) (C.f b) ≫ m b := by
  apply (cancel_mono j).mp
  have hpb : pullback.fst (C.f a) (C.f b) ≫ C.f a =
      pullback.snd (C.f a) (C.f b) ≫ C.f b := pullback.condition
  simpa only [Category.assoc, hm] using congrArg (fun k => k ≫ f) hpb

def monoOpenCoverDescend : X ⟶ Z :=
  C.glueMorphisms m (monoOpenCoverDescent_overlap C f j m hm)

theorem monoOpenCoverDescend_read (a : C.I₀) :
    C.f a ≫ monoOpenCoverDescend C f j m hm = m a :=
  C.ι_glueMorphisms _ _ _

theorem monoOpenCoverDescend_over : monoOpenCoverDescend C f j m hm ≫ j = f := by
  apply C.hom_ext
  intro a
  rw [← Category.assoc, monoOpenCoverDescend_read, hm]

#print axioms monoOpenCoverDescend_read
#print axioms monoOpenCoverDescend_over
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoOpenCoverDescent
