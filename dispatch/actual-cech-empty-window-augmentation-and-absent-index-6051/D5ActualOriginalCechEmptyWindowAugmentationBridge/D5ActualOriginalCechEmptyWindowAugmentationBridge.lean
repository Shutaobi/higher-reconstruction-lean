import D5ActualOriginalCechAnchorHZero
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! Compare the empty-intersection coefficient with the actual
augmentation from T, on the literal original opens. These are
pointwise equalities of original restrictions, not a claim about
cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechAugmentationLeg_emptyWindow_sections (x : chartSections V T) :
    (nativeD5OriginalCechAugmentationLeg K T ∅).val.app (op V) x =
      T.val.presheaf.map (eqToHom (nativeD5OriginalCechWindow_empty K V)).op x := by
  let A := nativeD5OriginalCechWindow K V ∅
  let e : A = V := nativeD5OriginalCechWindow_empty K V
  have q : (homOfLE (show A ≤ V from inf_le_left)).op = (eqToHom e).op :=
    Subsingleton.elim _ _
  exact (nativeD5OriginalCechAugmentationLeg_sections K T ∅ V x).trans
    (congrArg (fun p : op V ⟶ op A => T.val.presheaf.map p x) q)

theorem nativeD5OriginalCechAugmentationLeg_throughEmptyWindow
    (s : Finset (Fin 6)) (x : chartSections V T) :
    (nativeD5OriginalCechCoefficientFace K T (Finset.empty_subset s)).val.app (op V)
        (T.val.presheaf.map (eqToHom (nativeD5OriginalCechWindow_empty K V)).op x) =
      (nativeD5OriginalCechAugmentationLeg K T s).val.app (op V) x := by
  let A := nativeD5OriginalCechWindow K V ∅
  let B := nativeD5OriginalCechWindow K V s
  let F := T.val.presheaf
  let q : op V ⟶ op A := (eqToHom (nativeD5OriginalCechWindow_empty K V)).op
  let r : op A ⟶ op B := (nativeD5OriginalCechWindow_restriction K V (Finset.empty_subset s)).op
  let u : op V ⟶ op B := (homOfLE (show B ≤ V from inf_le_left)).op
  have path : q ≫ r = u := Subsingleton.elim _ _
  have maps : F.map q ≫ F.map r = F.map u := by rw [← F.map_comp, path]
  have read : F.map r (F.map q x) = F.map u x :=
    congrArg (fun f : F.obj (op V) ⟶ F.obj (op B) => f x) maps
  exact (nativeD5OriginalCechCoefficientFace_sections K T (Finset.empty_subset s) V (F.map q x)).trans
    (read.trans (nativeD5OriginalCechAugmentationLeg_sections K T s V x).symm)

theorem nativeD5OriginalCechAnchorH_zero_augmentation_throughEmptyWindow
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (s : Finset (Fin 6)) (c : NativeD5OriginalCechSectionSlots K T V 0) :
    (nativeD5OriginalCechCoefficientFace K T (Finset.empty_subset s)).val.app (op V)
        (T.val.presheaf.map (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h ∅).symm).op
          (c (nativeD5OriginalCechAnchorSingletonIndex a))) =
      (nativeD5OriginalCechAugmentationLeg K T s).val.app (op V)
        (nativeD5OriginalCechAnchorH_zero K T V a h c) := by
  let i := nativeD5OriginalCechAnchorSingletonIndex a
  let A := nativeD5OriginalCechWindow K V ∅
  let B := nativeD5OriginalCechWindow K V i.val
  let F := T.val.presheaf
  let p : op B ⟶ op A := (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h ∅).symm).op
  let q : op B ⟶ op V := (eqToHom ((nativeD5OriginalCechAnchorSingletonWindow_iff_contained K V a).mpr h).symm).op
  let r : op V ⟶ op A := (eqToHom (nativeD5OriginalCechWindow_empty K V)).op
  have path : q ≫ r = p := Subsingleton.elim _ _
  have maps : F.map q ≫ F.map r = F.map p := by rw [← F.map_comp, path]
  have read : F.map p (c i) = F.map r (F.map q (c i)) :=
    (congrArg (fun f : F.obj (op B) ⟶ F.obj (op A) => f (c i)) maps).symm
  have hread : nativeD5OriginalCechAnchorH_zero K T V a h c = F.map q (c i) :=
    nativeD5OriginalCechAnchorH_zero_apply K T V a h c
  have same : F.map p (c i) = F.map r (nativeD5OriginalCechAnchorH_zero K T V a h c) :=
    read.trans (congrArg (fun y : chartSections V T => F.map r y) hread.symm)
  exact (congrArg (fun y : chartSections A T =>
      (nativeD5OriginalCechCoefficientFace K T (Finset.empty_subset s)).val.app (op V) y) same).trans
    (nativeD5OriginalCechAugmentationLeg_throughEmptyWindow K T V s (nativeD5OriginalCechAnchorH_zero K T V a h c))

#print axioms nativeD5OriginalCechAugmentationLeg_emptyWindow_sections
#print axioms nativeD5OriginalCechAugmentationLeg_throughEmptyWindow
#print axioms nativeD5OriginalCechAnchorH_zero_augmentation_throughEmptyWindow
end HigherReconstruction.D5ActualAffine
end
