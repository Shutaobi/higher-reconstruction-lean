import D5ActualOriginalOldSameUExtReflectedMiddleFinitePresentation
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualSpecOpenPresentationAlongIso

/-! The middle of the same old reflected cocycle extension is finitely
presented on the literal old inverse singleton charts. No independent
affine witness or section of the quotient is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSelfExtensionSingletonSpec (a : Fin 6) :
    NativeActualSpecOpenPresentation
      (nativeD5OriginalOldOpenOfNative K (nativeD5OriginalSixOrderedAtlas K a)) := by
  let P : NativeActualSpecOpenPresentation (nativeD5OriginalSixOrderedAtlas K a) := by
    simpa only [nativeAtlasFiniteIntersection, Finset.inf_singleton] using
      nativeD5OriginalFiniteFaceSpecPresentation K ({a} : Finset (Fin 6)) (Finset.singleton_nonempty a)
  exact (P.alongIso (nativeToIndependentOldRawIso K)).alongIso
    (nativeD5IndependentOldActualGraphInput K).independentIso

variable (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUExtReflected_singletonMiddleFinitePresentation
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (L : (independentOldRawScheme K).Opens) (_ : x ∈ L) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U L (Fin n)))
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0) (a : Fin 6) :
    let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K (nativeD5OriginalSixOrderedAtlas K a)
    Module.FinitePresentation (chartRing W) (chartSections W S.middle) :=
  nativeD5OriginalOldSameUExtReflected_middleFinitePresentation K U localRetracts c closed
    (nativeD5OriginalSixOrderedAtlas K a) a le_rfl (nativeD5OriginalOldSelfExtensionSingletonSpec K a)

#print axioms nativeD5OriginalOldSelfExtensionSingletonSpec
#print axioms nativeD5OriginalOldSameUExtReflected_singletonMiddleFinitePresentation
end HigherReconstruction.D5ActualAffine
end
