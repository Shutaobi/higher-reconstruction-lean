import D5ActualOriginalCechProductProjection
import D5ActualMeetSectionMorphismLocalEnd
import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndModuleSheaf

/-! An actual arrow T → C⁰(T) yields a literal End(T) Čech
zero-cochain. Each original one-face arrow is read on the actual
top-meet coefficient; no choice of unrelated local bases is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (F : T ⟶ nativeD5OriginalCechProductModuleSheaf K T 0)

def nativeD5OriginalCechEndCochainOfAugmentedArrow :
    NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 0 :=
  fun s =>
    let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
    let W := nativeD5OriginalCechWindow K ⊤ s.val
    let f : T ⟶ nativeActualMeetCoefficientSheaf Ω T := F ≫ nativeD5OriginalCechProductProjection K T 0 s
    nativeActualMeetEndRestrict Ω W inf_le_right T (nativeActualMeetSectionMorphismLocalEnd Ω T f).meetEnd

theorem nativeD5OriginalCechEndCochainOfAugmentedArrow_read
    (s : Intersection 6 0) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ s.val) (z : chartSections V T) :
    let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
    nativeActualMeetSectionsIncl Ω V T
      (nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T
        (nativeD5OriginalCechEndCochainOfAugmentedArrow K T F s) z) =
      (F.val.app (op V) z : NativeD5OriginalCechSectionSlots K T V 0) s := by
  let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  let k : W ≤ Ω := inf_le_right
  let P := nativeD5OriginalCechProductProjection K T 0 s
  let f : T ⟶ nativeActualMeetCoefficientSheaf Ω T := F ≫ P
  let u := nativeActualMeetSectionMorphismLocalEnd Ω T f
  have e : nativeActualMeetInsideEndRead W V h T (nativeD5OriginalCechEndCochainOfAugmentedArrow K T F s) =
      nativeActualMeetSectionMorphismInside Ω T V (h.trans k) f :=
    (nativeActualMeetEndRestrict_insideRead Ω W V k h T u.meetEnd).trans (u.meetEnd_inside_read V (h.trans k))
  exact (congrArg (fun g : NativeActualEndOnOpen T V => nativeActualMeetSectionsIncl Ω V T (g z)) e).trans
    ((nativeActualMeetSectionMorphismInside_read Ω T V (h.trans k) f z).trans
      (nativeD5OriginalCechProductProjection_sections K T 0 s V (F.val.app (op V) z)))

#print axioms nativeD5OriginalCechEndCochainOfAugmentedArrow
#print axioms nativeD5OriginalCechEndCochainOfAugmentedArrow_read
end HigherReconstruction.D5ActualAffine
end
