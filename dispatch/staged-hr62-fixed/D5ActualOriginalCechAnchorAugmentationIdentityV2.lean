import D5ActualOriginalCechCoefficientAugmentationLeg
import D5ActualOriginalCechAnchorDiagonalSummand

/-! The degree -1 anchor identity, from the actual original T.
The singleton deletes to the augmentation index and has a single
positive sign. The local retraction is available exactly on test
opens contained in the original anchor chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechAnchorSingletonWindow_iff_contained
    (V : (literalSixChartScheme K).Opens) (a : Fin 6) :
    nativeD5OriginalCechWindow K V (insert a (∅ : Finset (Fin 6))) = V ↔
      V ≤ nativeD5OriginalSixOrderedAtlas K a := by
  constructor
  · intro e
    have leChart : nativeD5OriginalCechWindow K V (insert a (∅ : Finset (Fin 6))) ≤
        nativeD5OriginalSixOrderedAtlas K a :=
      inf_le_right.trans (nativeAtlasFiniteIntersection_le (nativeD5OriginalSixOrderedAtlas K)
        (Finset.mem_insert_self a (∅ : Finset (Fin 6))))
    exact e ▸ leChart
  · intro h
    exact (nativeD5OriginalCechWindow_anchor_open K V a h ∅).trans
      (nativeD5OriginalCechWindow_empty K V)

theorem nativeD5OriginalCechAnchorAugmentationIdentity
    (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (x : chartSections V T) :
    let S : Finset (Fin 6) := insert a ∅
    let e := (nativeD5OriginalCechAnchorSingletonWindow_iff_contained K V a).mpr h
    S.erase a = ∅ ∧
      sign S a • T.val.presheaf.map (eqToHom e.symm).op
        ((nativeD5OriginalCechAugmentationLeg K T S).val.app (op V) x) = x := by
  let S : Finset (Fin 6) := insert a ∅
  let A := nativeD5OriginalCechWindow K V S
  let e : A = V := (nativeD5OriginalCechAnchorSingletonWindow_iff_contained K V a).mpr h
  let F := T.val.presheaf
  let r : op V ⟶ op A := (homOfLE (show A ≤ V from inf_le_left)).op
  let p : op A ⟶ op V := (eqToHom e.symm).op
  have same : r ≫ p = 𝟙 (op V) := Subsingleton.elim _ _
  have composite : F.map r ≫ F.map p = 𝟙 (F.obj (op V)) := by
    rw [← F.map_comp, same, F.map_id]
  have read : F.map p (F.map r x) = x :=
    congrArg (fun f : F.obj (op V) ⟶ F.obj (op V) => f x) composite
  have epsilon : sign S a = 1 :=
    (nativeActualCechSign_insert_anchor (∅ : Finset (Fin 6)) a).trans (by simp)
  refine ⟨?_, ?_⟩
  · simp
  · change sign S a • F.map p ((nativeD5OriginalCechAugmentationLeg K T S).val.app (op V) x) = x
    rw [epsilon, one_smul, nativeD5OriginalCechAugmentationLeg_sections]
    exact read

#print axioms nativeD5OriginalCechAnchorSingletonWindow_iff_contained
#print axioms nativeD5OriginalCechAnchorAugmentationIdentity
end HigherReconstruction.D5ActualAffine
end
