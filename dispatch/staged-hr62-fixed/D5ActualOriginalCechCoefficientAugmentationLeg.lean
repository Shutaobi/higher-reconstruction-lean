import D5ActualOriginalCechCoefficientFace

/-! One ordinary augmentation leg from the very same original T to
an actual Čech coefficient sheaf. It is the actual restriction on
each open of the original scheme, with the same scalar restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable {X : Scheme.{u}}

def nativeActualMeetSectionsAugmentation (W : X.Opens) (T : X.Modules) :
    T.val.presheaf ⟶ nativeActualMeetSections W T where
  app V := T.val.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op
  naturality := by
    intro U V f
    change T.val.presheaf.map f ≫
        T.val.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op =
      T.val.presheaf.map (homOfLE (inf_le_left : U.unop ⊓ W ≤ U.unop)).op ≫
        T.val.presheaf.map ((nativeActualMeetOpenFunctor W).op.map f)
    rw [← T.val.presheaf.map_comp, ← T.val.presheaf.map_comp]
    exact congrArg (fun k : U ⟶ op (V.unop ⊓ W) => T.val.presheaf.map k) (Subsingleton.elim _ _)

def nativeActualMeetCoefficientAugmentationLeg (W : X.Opens) (T : X.Modules) :
    T ⟶ nativeActualMeetCoefficientSheaf W T := by
  refine ⟨PresheafOfModules.homMk (nativeActualMeetSectionsAugmentation W T) ?_⟩
  intro V r x
  let f : V ⟶ op (V.unop ⊓ W) := (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op
  change T.val.map f (r • x) = (X.ringCatSheaf.val.map f).hom r • T.val.map f x
  exact T.val.map_smul f r x

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechAugmentationLeg (s : Finset (Fin 6)) :
    T ⟶ nativeD5OriginalCechCoefficientSheaf K T s :=
  nativeActualMeetCoefficientAugmentationLeg
    (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) T

theorem nativeD5OriginalCechAugmentationLeg_sections (s : Finset (Fin 6))
    (V : (literalSixChartScheme K).Opens) (x : chartSections V T) :
    (nativeD5OriginalCechAugmentationLeg K T s).val.app (op V) x =
      T.val.map (homOfLE (show nativeD5OriginalCechWindow K V s ≤ V from inf_le_left)).op x :=
  rfl

#print axioms nativeActualMeetSectionsAugmentation
#print axioms nativeActualMeetCoefficientAugmentationLeg
#print axioms nativeD5OriginalCechAugmentationLeg
#print axioms nativeD5OriginalCechAugmentationLeg_sections
end HigherReconstruction.D5ActualAffine
end
