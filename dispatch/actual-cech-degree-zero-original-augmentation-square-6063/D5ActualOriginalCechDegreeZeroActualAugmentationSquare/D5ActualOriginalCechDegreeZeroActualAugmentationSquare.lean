import D5ActualOriginalCechEmptyWindowAugmentationBridge

/-! On the inserted degree-zero support, the actual anchor
restriction of a singleton entry equals the other restriction of
the actual augmentation of H₀. This uses the same-T empty-window
bridge and equality of the two actual composed open restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeD5OriginalCechDegreeZero_anchor_subset
    (s : Intersection 6 0) (a : Fin 6) :
    (nativeD5OriginalCechAnchorSingletonIndex a).val ⊆ insert a s.val := by
  intro j hj
  change j ∈ insert a (∅ : Finset (Fin 6)) at hj
  rcases Finset.mem_insert.mp hj with e | no
  · exact Finset.mem_insert.mpr (Or.inl e)
  · simp at no

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechDegreeZero_actualAugmentationSquare
    (s : Intersection 6 0) (c : NativeD5OriginalCechSectionSlots K T V 0) :
    (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s.val)).val.app (op V)
        ((nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V)
          (nativeD5OriginalCechAnchorH_zero K T V a h c)) =
      (nativeD5OriginalCechCoefficientFace K T (nativeD5OriginalCechDegreeZero_anchor_subset s a)).val.app
        (op V) (c (nativeD5OriginalCechAnchorSingletonIndex a)) := by
  let i := nativeD5OriginalCechAnchorSingletonIndex a
  let A := nativeD5OriginalCechWindow K V i.val
  let O := nativeD5OriginalCechWindow K V ∅
  let B := nativeD5OriginalCechWindow K V s.val
  let C := nativeD5OriginalCechWindow K V (insert a s.val)
  let F := T.val.presheaf
  let p : op A ⟶ op O := (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h ∅).symm).op
  let r : op O ⟶ op B := (nativeD5OriginalCechWindow_restriction K V (Finset.empty_subset s.val)).op
  let q : op B ⟶ op C := (nativeD5OriginalCechWindow_restriction K V (Finset.subset_insert a s.val)).op
  let w : op A ⟶ op C :=
    (nativeD5OriginalCechWindow_restriction K V (nativeD5OriginalCechDegreeZero_anchor_subset s a)).op
  let z : chartSections O T := F.map p (c i)
  let emptyFace := (nativeD5OriginalCechCoefficientFace K T (Finset.empty_subset s.val)).val.app (op V)
  let outFace := (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s.val)).val.app (op V)
  let anchorFace :=
    (nativeD5OriginalCechCoefficientFace K T (nativeD5OriginalCechDegreeZero_anchor_subset s a)).val.app (op V)
  have emptyRead : emptyFace z =
      (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V)
        (nativeD5OriginalCechAnchorH_zero K T V a h c) :=
    nativeD5OriginalCechAnchorH_zero_augmentation_throughEmptyWindow K T V a h s.val c
  have path : (p ≫ r) ≫ q = w := Subsingleton.elim _ _
  have maps : (F.map p ≫ F.map r) ≫ F.map q = F.map w := by
    rw [← F.map_comp, ← F.map_comp, path]
  have read : F.map q (F.map r z) = F.map w (c i) :=
    congrArg (fun f : F.obj (op A) ⟶ F.obj (op C) => f (c i)) maps
  calc
    _ = outFace (emptyFace z) := congrArg (fun y : chartSections B T => outFace y) emptyRead.symm
    _ = F.map q (emptyFace z) :=
      nativeD5OriginalCechCoefficientFace_sections K T (Finset.subset_insert a s.val) V (emptyFace z)
    _ = F.map q (F.map r z) := congrArg (fun y : chartSections B T => F.map q y)
      (nativeD5OriginalCechCoefficientFace_sections K T (Finset.empty_subset s.val) V z)
    _ = F.map w (c i) := read
    _ = anchorFace (c i) :=
      (nativeD5OriginalCechCoefficientFace_sections K T (nativeD5OriginalCechDegreeZero_anchor_subset s a)
        V (c i)).symm

#print axioms nativeD5OriginalCechDegreeZero_anchor_subset
#print axioms nativeD5OriginalCechDegreeZero_actualAugmentationSquare
end HigherReconstruction.D5ActualAffine
end
