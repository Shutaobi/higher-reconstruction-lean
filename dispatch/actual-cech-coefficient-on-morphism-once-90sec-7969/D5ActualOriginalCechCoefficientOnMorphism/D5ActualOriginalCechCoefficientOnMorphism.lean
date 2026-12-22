import D5ActualMeetCoefficientModuleMap
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! On each actual original window, apply a genuine morphism of
coefficient sheaves. This is change of coefficients on the fixed
open, not a change of test open or a derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N)
variable (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechCoefficientOnMorphism (s : Finset (Fin 6)) :
    chartSections V (nativeD5OriginalCechCoefficientSheaf K M s) →+
      chartSections V (nativeD5OriginalCechCoefficientSheaf K N s) :=
  ((nativeActualMeetCoefficientModuleMap
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) q).val.app
      (op V)).hom.toAddMonoidHom

theorem nativeD5OriginalCechCoefficientOnMorphism_read (s : Finset (Fin 6))
    (x : chartSections V (nativeD5OriginalCechCoefficientSheaf K M s)) :
    (nativeD5OriginalCechCoefficientOnMorphism K q V s x :
        chartSections (nativeD5OriginalCechWindow K V s) N) =
      q.val.app (op (nativeD5OriginalCechWindow K V s)) x := rfl

theorem nativeD5OriginalCechCoefficientOnMorphism_face {s t : Finset (Fin 6)}
    (h : s ⊆ t) (x : chartSections V (nativeD5OriginalCechCoefficientSheaf K M s)) :
    nativeD5OriginalCechCoefficientOnMorphism K q V t
        ((nativeD5OriginalCechCoefficientFace K M h).val.app (op V) x) =
      (nativeD5OriginalCechCoefficientFace K N h).val.app (op V)
        (nativeD5OriginalCechCoefficientOnMorphism K q V s x) := by
  let r := (nativeD5OriginalCechWindow_restriction K V h).op
  change q.val.app (op (nativeD5OriginalCechWindow K V t)) (M.val.map r x) =
    N.val.map r (q.val.app (op (nativeD5OriginalCechWindow K V s)) x)
  exact PresheafOfModules.naturality_apply q.val r x

theorem nativeD5OriginalCechCoefficientOnMorphism_augmentationLeg (s : Finset (Fin 6))
    (x : chartSections V M) :
    nativeD5OriginalCechCoefficientOnMorphism K q V s
        ((nativeD5OriginalCechAugmentationLeg K M s).val.app (op V) x) =
      (nativeD5OriginalCechAugmentationLeg K N s).val.app (op V) (q.val.app (op V) x) := by
  let W := nativeD5OriginalCechWindow K V s
  let r : op V ⟶ op W := (homOfLE (show W ≤ V from inf_le_left)).op
  change q.val.app (op W) (M.val.map r x) = N.val.map r (q.val.app (op V) x)
  exact PresheafOfModules.naturality_apply q.val r x

#print axioms nativeD5OriginalCechCoefficientOnMorphism
#print axioms nativeD5OriginalCechCoefficientOnMorphism_read
#print axioms nativeD5OriginalCechCoefficientOnMorphism_face
#print axioms nativeD5OriginalCechCoefficientOnMorphism_augmentationLeg
end HigherReconstruction.D5ActualAffine
end
