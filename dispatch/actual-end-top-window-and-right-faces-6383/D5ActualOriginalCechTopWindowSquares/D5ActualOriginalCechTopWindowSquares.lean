import D5ActualOriginalCechTopWindowAddEquiv
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! The literal top-window transport respects both original Čech
face restrictions and the original augmentation on the same
coefficient sheaf. These are ordinary section squares. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechTopWindowAddEquiv_face (E : (literalSixChartScheme K).Modules)
    {s t : Finset (Fin 6)} (h : s ⊆ t) (x : chartSections (nativeD5OriginalCechWindow K ⊤ s) E) :
    nativeD5OriginalCechTopWindowAddEquiv K E t
      (E.val.presheaf.map (nativeD5OriginalCechWindow_restriction K ⊤ h).op x) =
    E.val.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset
      (nativeD5OriginalSixOrderedAtlas K) h)).op (nativeD5OriginalCechTopWindowAddEquiv K E s x) := by
  let F := E.val.presheaf
  let V (p : Finset (Fin 6)) := nativeD5OriginalCechWindow K ⊤ p
  let W (p : Finset (Fin 6)) := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) p
  let p : op (V s) ⟶ op (V t) := (nativeD5OriginalCechWindow_restriction K ⊤ h).op
  let q : op (W s) ⟶ op (W t) :=
    (homOfLE (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) h)).op
  let a : op (V s) ⟶ op (W s) := (nativeD5OriginalCechTopWindowIncl K s).op
  let b : op (V t) ⟶ op (W t) := (nativeD5OriginalCechTopWindowIncl K t).op
  have thin : p ≫ b = a ≫ q := Subsingleton.elim _ _
  have eq : F.map p ≫ F.map b = F.map a ≫ F.map q := by
    rw [← F.map_comp, ← F.map_comp, thin]
  change (F.map p ≫ F.map b) x = (F.map a ≫ F.map q) x
  exact congrArg (fun k : F.obj (op (V s)) ⟶ F.obj (op (W t)) => k x) eq

theorem nativeD5OriginalCechTopWindowAddEquiv_augmentationLeg (E : (literalSixChartScheme K).Modules)
    (s : Finset (Fin 6)) (x : chartSections (⊤ : (literalSixChartScheme K).Opens) E) :
    nativeD5OriginalCechTopWindowAddEquiv K E s
      ((nativeD5OriginalCechAugmentationLeg K E s).val.app (op (⊤ : (literalSixChartScheme K).Opens)) x) =
    E.val.presheaf.map (homOfLE (show nativeAtlasFiniteIntersection
      (nativeD5OriginalSixOrderedAtlas K) s ≤ ⊤ from le_top)).op x := by
  let F := E.val.presheaf
  let V := nativeD5OriginalCechWindow K ⊤ s
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let Z : (literalSixChartScheme K).Opens := ⊤
  let p : op Z ⟶ op V := (homOfLE (show V ≤ Z from le_top)).op
  let a : op V ⟶ op W := (nativeD5OriginalCechTopWindowIncl K s).op
  let q : op Z ⟶ op W := (homOfLE (show W ≤ Z from le_top)).op
  have thin : p ≫ a = q := Subsingleton.elim _ _
  have eq : F.map p ≫ F.map a = F.map q := by
    rw [← F.map_comp, thin]
  change (F.map p ≫ F.map a) x = F.map q x
  exact congrArg (fun k : F.obj (op Z) ⟶ F.obj (op W) => k x) eq

#print axioms nativeD5OriginalCechTopWindowAddEquiv_face
#print axioms nativeD5OriginalCechTopWindowAddEquiv_augmentationLeg
end HigherReconstruction.D5ActualAffine
end
