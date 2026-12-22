import D5ActualPublishedClosedFibreSameULocalModuleSectionEquiv

/-! The forward map of the checked actual top-window comparison is
exactly evaluation of the fixed inclusion followed by the original
chosen projection, with the literal ring coordinates in between. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)

theorem nativeD5OriginalKappaSameULocalModuleSectionEquiv_reads
    (x : chartSections (publishedClosedFibreFiniteOpen K c i hi (s.image nativeD5SixChartIndex))
      (nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs)) :
    let I := s.image nativeD5SixChartIndex
    let W := publishedClosedFibreFiniteOpen K c i hi I
    let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
    let e := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
    nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs x =
      F.projection (nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I F.n
        ((nativeActualModuleFixedInclusion e).val.app (op W) x)) := rfl

#print axioms nativeD5OriginalKappaSameULocalModuleSectionEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
