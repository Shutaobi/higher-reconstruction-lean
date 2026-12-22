import D5ActualOriginalOldSameUExtReflectedMiddleFinitePresentation
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualSpecOpenPresentationAlongIso

/-! The original finite affine intersections, including every pair
overlap, have finitely presented sections of the same reflected middle.
No local frame of the middle, splitting, or comparison of cohomology
is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSelfExtensionFiniteFaceSpec (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualSpecOpenPresentation (nativeD5OriginalOldOpenOfNative K (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) :=
  ((nativeD5OriginalFiniteFaceSpecPresentation K s hs).alongIso (nativeToIndependentOldRawIso K)).alongIso
    (nativeD5IndependentOldActualGraphInput K).independentIso

variable (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUExtReflected_finiteFaceMiddleFinitePresentation
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (L : (independentOldRawScheme K).Opens) (_ : x ∈ L) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U L (Fin n)))
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)
    Module.FinitePresentation (chartRing W) (chartSections W S.middle) := by
  have ha : hs.choose ∈ s := hs.choose_spec
  have hle : nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s ≤
      nativeD5OriginalSixOrderedAtlas K hs.choose :=
    nativeAtlasFiniteIntersection_le (nativeD5OriginalSixOrderedAtlas K) ha
  exact nativeD5OriginalOldSameUExtReflected_middleFinitePresentation K U localRetracts c closed
    (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) hs.choose hle (nativeD5OriginalOldSelfExtensionFiniteFaceSpec K s hs)

#print axioms nativeD5OriginalOldSelfExtensionFiniteFaceSpec
#print axioms nativeD5OriginalOldSameUExtReflected_finiteFaceMiddleFinitePresentation
end HigherReconstruction.D5ActualAffine
end
