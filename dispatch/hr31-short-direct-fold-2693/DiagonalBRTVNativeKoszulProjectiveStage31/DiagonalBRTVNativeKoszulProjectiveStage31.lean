import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import Mathlib.Algebra.Module.Projective

/-! The full termwise-projective strict Koszul stage and the localization
at genuine underlying quasi-isomorphisms.  Its map to the independently
built all-K localization is the actual inclusion, not an assumed
equivalence or a different model on ordinary arrows. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k]

structure ProjectiveStage31 (F : P k I) where
  base : KoszulBounded31 F
  projective : ∀ i, Module.Projective (P k I) (base.base.cochain.X i)

namespace ProjectiveStage31
variable {F : P k I}

instance category31 : Category.{u} (ProjectiveStage31 F) where
  Hom A B := A.base ⟶ B.base
  id A := 𝟙 A.base
  comp f g := f ≫ g
  id_comp {A B} f := by
    change (𝟙 A.base) ≫ (f : A.base ⟶ B.base) = f
    exact Category.id_comp f
  comp_id {A B} f := by
    change (f : A.base ⟶ B.base) ≫ (𝟙 B.base) = f
    exact Category.comp_id f
  assoc {A B C D} f g h := by
    change ((f : A.base ⟶ B.base) ≫ (g : B.base ⟶ C.base)) ≫ (h : C.base ⟶ D.base) =
      (f : A.base ⟶ B.base) ≫ ((g : B.base ⟶ C.base) ≫ (h : C.base ⟶ D.base))
    exact Category.assoc f g h

variable (F)

def forget31 : ProjectiveStage31 F ⥤ KoszulBounded31 F where
  obj A := A.base
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def quasi31 : MorphismProperty (ProjectiveStage31 F) :=
  fun A B f => KoszulBounded31.quasi31 F (f : A.base ⟶ B.base)

abbrev first31 := (quasi31 F).Localization

abbrev q31 : ProjectiveStage31 F ⥤ first31 F := (quasi31 F).Q

theorem inclusion_inverts31 :
    (quasi31 F).IsInvertedBy (forget31 F ⋙ KoszulBounded31.q31 F) := by
  intro A B f hf
  exact KoszulBounded31.q31_inverts (f : A.base ⟶ B.base) hf

def firstToNative31 : first31 F ⥤ KoszulBounded31.derived31 F :=
  Localization.Construction.lift (forget31 F ⋙ KoszulBounded31.q31 F) (inclusion_inverts31 F)

theorem firstToNative_fac31 :
    q31 F ⋙ firstToNative31 F = forget31 F ⋙ KoszulBounded31.q31 F :=
  Localization.Construction.fac _ (inclusion_inverts31 F)

#print axioms category31
#print axioms inclusion_inverts31
#print axioms firstToNative_fac31
end ProjectiveStage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
