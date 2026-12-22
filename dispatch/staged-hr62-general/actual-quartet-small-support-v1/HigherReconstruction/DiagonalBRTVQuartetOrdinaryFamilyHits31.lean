import HigherReconstruction.DiagonalBRTVOriginalHZeroCancelWhiskerEquiv31

/-! Density of the exact chosen object family moves along the
actual unit and counit of an ordinary equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe i a b
variable {I : Type i} {A : Type a} {B : Type b}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]

def QuartetFamilyHits31 (x : I → A) : Prop := ∀ X : A, ∃ n, Nonempty (x n ≅ X)

theorem quartetFamilyHits_image31 (E : A ≌ B) (x : I → A) (h : QuartetFamilyHits31 x) :
    QuartetFamilyHits31 (fun n => E.functor.obj (x n)) := by
  intro Y
  obtain ⟨n,⟨j⟩⟩ := h (E.inverse.obj Y)
  exact ⟨n,⟨E.functor.mapIso j ≪≫ E.counitIso.app Y⟩⟩

theorem quartetFamilyHits_inverseImage31 (E : A ≌ B) (x : I → B) (h : QuartetFamilyHits31 x) :
    QuartetFamilyHits31 (fun n => E.inverse.obj (x n)) :=
  quartetFamilyHits_image31 E.symm x h

#print axioms quartetFamilyHits_image31
#print axioms quartetFamilyHits_inverseImage31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
