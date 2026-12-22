import D5ActualOriginalEndSheafTopSlot
import D5ActualOriginalCechTopWindowSquares
import D5ActualMeetEndGenuineRestrictFace

/-! The nonempty original End-sheaf sections carry both exact face
restrictions to the old localized End faces. Nothing is identified
by matching only the chart rings or only their closed points. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

theorem nativeD5OriginalEndSheafTopSlotAddEquiv_face
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
    (x : chartSections (nativeD5OriginalCechWindow K ⊤ s) (nativeActualMeetEndModuleSheaf T)) :
    let E := nativeActualMeetEndModuleSheaf T
    let ht : t.Nonempty := ⟨hs.choose, h hs.choose_spec⟩
    ((nativeD5OriginalSixLocalizedFaces K T point).face hs h).map
        (nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s hs x) =
      nativeD5OriginalEndSheafTopSlotAddEquiv K a T point t ht
        (E.val.presheaf.map (nativeD5OriginalCechWindow_restriction K ⊤ h).op x) := by
  let A := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection A s
  let V := nativeAtlasFiniteIntersection A t
  let l := nativeAtlasFiniteIntersection_subset A h
  let E := nativeActualMeetEndModuleSheaf T
  let y : End (nativeActualMeetCoefficientSheaf W T) :=
    nativeD5OriginalCechTopWindowAddEquiv K E s x
  have read : nativeD5OriginalCechTopWindowAddEquiv K E t
      (E.val.presheaf.map (nativeD5OriginalCechWindow_restriction K ⊤ h).op x) =
      nativeActualMeetEndRestrict W V l T y :=
    (nativeD5OriginalCechTopWindowAddEquiv_face K E h x).trans
      (nativeActualMeetEndModuleSheaf_restrict T l y)
  change ((nativeD5OriginalSixLocalizedFaces K T point).face hs h).map
      (nativeActualMeetInsideEndRead W W le_rfl T y) =
    nativeActualMeetInsideEndRead V V le_rfl T
      (nativeD5OriginalCechTopWindowAddEquiv K E t
        (E.val.presheaf.map (nativeD5OriginalCechWindow_restriction K ⊤ h).op x))
  exact (nativeD5OriginalCechGenuineEndRestrict_reads_face K T point hs h y).trans
    (congrArg (nativeActualMeetInsideEndRead V V le_rfl T) read.symm)

#print axioms nativeD5OriginalEndSheafTopSlotAddEquiv_face
end HigherReconstruction.D5ActualAffine
end
