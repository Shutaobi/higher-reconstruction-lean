import D5ActualAtlasLocalEndMeetLift

/-! Restrict a genuine end of C_W(T) by its actual local action on
the opens below V, then realize it in C_V(T). This does not define
restriction by transport through the section-end comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private def nativeActualMeetEndRestrictLocal (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f : End (nativeActualMeetCoefficientSheaf W T)) : AtlasLocalEnd T V where
  on Z hz := nativeActualMeetInsideEndRead W Z (hz.trans h) T f
  natural U Z hz hU x := by
    simpa only [nativeActualSectionsRestriction_apply] using
      nativeActualMeetInsideEndRead_natural W U Z (hU.trans h) hz T f x

def nativeActualMeetEndRestrict (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f : End (nativeActualMeetCoefficientSheaf W T)) : End (nativeActualMeetCoefficientSheaf V T) :=
  (nativeActualMeetEndRestrictLocal W V h T f).meetEnd

theorem nativeActualMeetEndRestrict_insideRead (W V Z : X.Opens) (h : V ≤ W)
    (hz : Z ≤ V) (T : X.Modules) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetInsideEndRead V Z hz T (nativeActualMeetEndRestrict W V h T f) =
      nativeActualMeetInsideEndRead W Z (hz.trans h) T f :=
  (nativeActualMeetEndRestrictLocal W V h T f).meetEnd_inside_read Z hz

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

theorem nativeD5OriginalCechGenuineEndRestrict_reads_face (K : Type u) [Field K] [CharZero K]
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
    (f : End (nativeD5OriginalCechCoefficientSheaf K T s)) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection U s
    let V := nativeAtlasFiniteIntersection U t
    let l := nativeAtlasFiniteIntersection_subset U h
    ((nativeD5OriginalSixLocalizedFaces K T point).face hs h).map
      (nativeActualMeetInsideEndRead W W le_rfl T f) =
    nativeActualMeetInsideEndRead V V le_rfl T (nativeActualMeetEndRestrict W V l T f) := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection U s
  let V := nativeAtlasFiniteIntersection U t
  let l := nativeAtlasFiniteIntersection_subset U h
  exact (nativeD5OriginalCechMeetEnd_reads_face K T point hs h f).trans
    (nativeActualMeetEndRestrict_insideRead W V V l le_rfl T f).symm

#print axioms nativeActualMeetEndRestrict_insideRead
#print axioms nativeD5OriginalCechGenuineEndRestrict_reads_face
end HigherReconstruction.D5ActualAffine
end
