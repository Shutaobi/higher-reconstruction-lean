import D5ActualOriginalCechMeetEndAlgIso
import D5ActualMeetEndGenuineRestrictFace

/-! The finite nonempty original End equivalences compare the actual
restriction on the genuine meet coefficients to the existing exact
localized End face. In particular neither projection of a pair has
been replaced by an abstract face. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

theorem nativeD5OriginalCechMeetEndAlgEquiv_face
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
    (f : End (nativeD5OriginalCechCoefficientSheaf K T s)) :
    let ht : t.Nonempty := ⟨hs.choose,h hs.choose_spec⟩
    let U := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection U s
    let V := nativeAtlasFiniteIntersection U t
    let l := nativeAtlasFiniteIntersection_subset U h
    let Cs := nativeD5OriginalCechCoefficientSheaf K T s
    let Ct := nativeD5OriginalCechCoefficientSheaf K T t
    letI : Algebra B (End Cs) := nativeActualGlobalEndBaseAlgebra a Cs
    letI : Algebra B (End Ct) := nativeActualGlobalEndBaseAlgebra a Ct
    letI : Algebra B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseAlgebra a W T
    letI : Algebra B (NativeActualCechEndSlot U T t) := nativeActualEndOnOpenBaseAlgebra a V T
    ((nativeD5OriginalSixLocalizedFaces K T point).face hs h).map
      (nativeD5OriginalCechMeetEndAlgEquiv K a T point s hs f) =
    nativeD5OriginalCechMeetEndAlgEquiv K a T point t ht (nativeActualMeetEndRestrict W V l T f) := by
  dsimp only
  simp only [nativeD5OriginalCechMeetEndAlgEquiv_apply]
  exact nativeD5OriginalCechGenuineEndRestrict_reads_face K T point hs h f

#print axioms nativeD5OriginalCechMeetEndAlgEquiv_face
end HigherReconstruction.D5ActualAffine
end
