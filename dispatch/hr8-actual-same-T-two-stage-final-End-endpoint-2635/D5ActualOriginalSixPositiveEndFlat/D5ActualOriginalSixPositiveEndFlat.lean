import D5ActualOriginalSixGammaCartanFlat
import D5ActualAtlasPositiveEndTermsFlat

/-! The positive terms of the old actual endomorphism Čech row
are flat over the original Cartan ring. This uses the explicitly
computed same scalar, not a flatness condition on the arc. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalSixPositiveEnd_flat
    {T : (literalSixChartScheme K).Modules}
    (P : NativeActualCechLocalizedFaces (nativeD5OriginalSixOrderedAtlas K) T) (n : ℕ) :
    letI : ∀ s, Module (OriginalParameters K) (NativeActualCechEndSlot (nativeD5OriginalSixOrderedAtlas K) T s) :=
      fun s => nativeActualEndOnOpenBaseModule
        (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
        (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) T
    Module.Flat (OriginalParameters K) (Positive 6 (NativeActualCechEndSlot (nativeD5OriginalSixOrderedAtlas K) T) n) :=
  nativeActualAtlasPositiveEndTerms_flat P
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
    (nativeD5OriginalSixGammaSingleton_flat K) n

#print axioms nativeD5OriginalSixPositiveEnd_flat
end HigherReconstruction.D5ActualAffine
end
