import D5ActualOriginalCechCoefficientAugmentationLeg

/-! Composition of original coefficient faces on actual sections,
and composition with the actual augmentation leg. Both equations
compare restrictions of the same original T along equal thin
morphisms of opens. No signed cancellation is asserted here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCoefficientFace_comp_sections
    {s t w : Finset (Fin 6)} (hs : s ⊆ t) (ht : t ⊆ w)
    (x : chartSections V (nativeD5OriginalCechCoefficientSheaf K T s)) :
    (nativeD5OriginalCechCoefficientFace K T ht).val.app (op V)
        ((nativeD5OriginalCechCoefficientFace K T hs).val.app (op V) x) =
      (nativeD5OriginalCechCoefficientFace K T (hs.trans ht)).val.app (op V) x := by
  let A := nativeD5OriginalCechWindow K V s
  let B := nativeD5OriginalCechWindow K V t
  let C := nativeD5OriginalCechWindow K V w
  let F := T.val.presheaf
  let f : op A ⟶ op B := (nativeD5OriginalCechWindow_restriction K V hs).op
  let g : op B ⟶ op C := (nativeD5OriginalCechWindow_restriction K V ht).op
  let j : op A ⟶ op C := (nativeD5OriginalCechWindow_restriction K V (hs.trans ht)).op
  let y : chartSections B T := (nativeD5OriginalCechCoefficientFace K T hs).val.app (op V) x
  have arrows : f ≫ g = j := Subsingleton.elim _ _
  have maps : F.map f ≫ F.map g = F.map j := by rw [← F.map_comp, arrows]
  calc
    _ = F.map g y := nativeD5OriginalCechCoefficientFace_sections K T ht V y
    _ = F.map g (F.map f x) := congrArg (fun z : chartSections B T => F.map g z)
      (nativeD5OriginalCechCoefficientFace_sections K T hs V x)
    _ = F.map j x := congrArg (fun k : F.obj (op A) ⟶ F.obj (op C) => k x) maps
    _ = _ := (nativeD5OriginalCechCoefficientFace_sections K T (hs.trans ht) V x).symm

theorem nativeD5OriginalCechCoefficientFace_comp_augmentationLeg
    {s t : Finset (Fin 6)} (p : s ⊆ t) (x : chartSections V T) :
    (nativeD5OriginalCechCoefficientFace K T p).val.app (op V)
        ((nativeD5OriginalCechAugmentationLeg K T s).val.app (op V) x) =
      (nativeD5OriginalCechAugmentationLeg K T t).val.app (op V) x := by
  let A := nativeD5OriginalCechWindow K V s
  let B := nativeD5OriginalCechWindow K V t
  let F := T.val.presheaf
  let f : op V ⟶ op A := (homOfLE (show A ≤ V from inf_le_left)).op
  let g : op A ⟶ op B := (nativeD5OriginalCechWindow_restriction K V p).op
  let j : op V ⟶ op B := (homOfLE (show B ≤ V from inf_le_left)).op
  let y : chartSections A T := (nativeD5OriginalCechAugmentationLeg K T s).val.app (op V) x
  have arrows : f ≫ g = j := Subsingleton.elim _ _
  have maps : F.map f ≫ F.map g = F.map j := by rw [← F.map_comp, arrows]
  calc
    _ = F.map g y := nativeD5OriginalCechCoefficientFace_sections K T p V y
    _ = F.map g (F.map f x) := congrArg (fun z : chartSections A T => F.map g z)
      (nativeD5OriginalCechAugmentationLeg_sections K T s V x)
    _ = F.map j x := congrArg (fun k : F.obj (op V) ⟶ F.obj (op B) => k x) maps
    _ = _ := (nativeD5OriginalCechAugmentationLeg_sections K T t V x).symm

#print axioms nativeD5OriginalCechCoefficientFace_comp_sections
#print axioms nativeD5OriginalCechCoefficientFace_comp_augmentationLeg
end HigherReconstruction.D5ActualAffine
end
