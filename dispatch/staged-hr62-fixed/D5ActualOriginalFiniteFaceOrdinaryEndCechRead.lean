import D5ActualOriginalFiniteFaceOrdinaryEnd
import D5ActualOriginalSixGlobalBaseScalarReads

/-! The ordinary End comparison on the original affine finite faces
uses the very same restrictions as the original ordered Čech row.
The input is an arbitrary local End family of the original bundle,
not merely a restriction of a globally supplied endomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))

theorem nativeD5OriginalFiniteFaceOrdinaryEnd_reads_originalRestriction
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
    (f : AtlasLocalEnd T (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
    letI := fun v : Finset (Fin 6) =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U v) T
    ((nativeD5OriginalSixLocalizedFaces K T point).nonemptyRestrictions a).restrict hs h
        (nativeD5OriginalFiniteFaceOrdinaryEnd K T point s hs f) =
      f.on (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h) := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let P : NativeActualCechLocalizedFaces U T := nativeD5OriginalSixLocalizedFaces K T point
  rw [nativeD5OriginalFiniteFaceOrdinaryEnd_apply]
  exact nativeActualEndLocalization_reads_atlasLocalEnd
    (nativeAtlasFiniteIntersection U s) (nativeAtlasFiniteIntersection U t)
    (nativeAtlasFiniteIntersection_subset U h) (P.denominators hs h)
    (P.ringLoc hs h) (P.modLoc hs h) (P.face hs h) f

#print axioms nativeD5OriginalFiniteFaceOrdinaryEnd_reads_originalRestriction
end HigherReconstruction.D5ActualAffine
end
