import Mathlib.CategoryTheory.Equivalence

/-! A specified middle arrow determines the actual composite
iso's hom after a functor. No object matching is used to infer
an ordinary arrow. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b
variable {A : Type a} {B : Type b}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]

theorem originalIsoTransMap_homRead31 (H : A ⥤ B) {X Y : A} {Z : B}
    (e : Z ≅ H.obj X) (i : X ≅ Y) (f : X ⟶ Y) (h : i.hom = f) :
    (e ≪≫ H.mapIso i).hom = e.hom ≫ H.map f :=
  congrArg (fun g : X ⟶ Y => e.hom ≫ H.map g) h

#print axioms originalIsoTransMap_homRead31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
