import D5ActualOriginalCechAnchorHPositive
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! Restrict the actual finite products of original T-coefficients
between test opens. The face and augmentation leg commute with
these maps by the naturality of the already constructed original
meet-presheaf arrows. No anchor or exactness condition is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)

def nativeD5OriginalCechCoefficientOpenRestriction (s : Finset (Fin 6)) :
    chartSections V (nativeD5OriginalCechCoefficientSheaf K T s) →+
      chartSections W (nativeD5OriginalCechCoefficientSheaf K T s) where
  toFun x := (nativeD5OriginalCechCoefficientSheaf K T s).val.presheaf.map (homOfLE h).op x
  map_zero' := map_zero _
  map_add' := map_add _

theorem nativeD5OriginalCechCoefficientOpenRestriction_read (s : Finset (Fin 6))
    (x : chartSections V (nativeD5OriginalCechCoefficientSheaf K T s)) :
    (nativeD5OriginalCechCoefficientOpenRestriction K T h s x :
        chartSections (nativeD5OriginalCechWindow K W s) T) =
      T.val.presheaf.map (homOfLE (show nativeD5OriginalCechWindow K W s ≤
        nativeD5OriginalCechWindow K V s from inf_le_inf h le_rfl)).op x := rfl

def nativeD5OriginalCechSectionOpenRestriction (n : ℕ) :
    NativeD5OriginalCechSectionSlots K T V n →+ NativeD5OriginalCechSectionSlots K T W n where
  toFun c s := nativeD5OriginalCechCoefficientOpenRestriction K T h s.val (c s)
  map_zero' := by
    funext s
    exact map_zero (nativeD5OriginalCechCoefficientOpenRestriction K T h s.val)
  map_add' c e := by
    funext s
    exact map_add (nativeD5OriginalCechCoefficientOpenRestriction K T h s.val) (c s) (e s)

theorem nativeD5OriginalCechCoefficientFace_openRestriction {s t : Finset (Fin 6)}
    (p : s ⊆ t) (x : chartSections V (nativeD5OriginalCechCoefficientSheaf K T s)) :
    nativeD5OriginalCechCoefficientOpenRestriction K T h t
        ((nativeD5OriginalCechCoefficientFace K T p).val.app (op V) x) =
      (nativeD5OriginalCechCoefficientFace K T p).val.app (op W)
        (nativeD5OriginalCechCoefficientOpenRestriction K T h s x) := by
  let A := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let B := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t
  let m := nativeActualMeetSectionsRestriction
    (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) p) T
  exact congrArg (fun f : (nativeActualMeetSections A T).obj (op V) ⟶
    (nativeActualMeetSections B T).obj (op W) => f x) (m.naturality (homOfLE h).op).symm

theorem nativeD5OriginalCechAugmentationLeg_openRestriction (s : Finset (Fin 6))
    (x : chartSections V T) :
    nativeD5OriginalCechCoefficientOpenRestriction K T h s
        ((nativeD5OriginalCechAugmentationLeg K T s).val.app (op V) x) =
      (nativeD5OriginalCechAugmentationLeg K T s).val.app (op W)
        (T.val.presheaf.map (homOfLE h).op x) := by
  let A := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let m := nativeActualMeetSectionsAugmentation A T
  exact congrArg (fun f : T.val.presheaf.obj (op V) ⟶
    (nativeActualMeetSections A T).obj (op W) => f x) (m.naturality (homOfLE h).op).symm

#print axioms nativeD5OriginalCechCoefficientOpenRestriction_read
#print axioms nativeD5OriginalCechSectionOpenRestriction
#print axioms nativeD5OriginalCechCoefficientFace_openRestriction
#print axioms nativeD5OriginalCechAugmentationLeg_openRestriction
end HigherReconstruction.D5ActualAffine
end
