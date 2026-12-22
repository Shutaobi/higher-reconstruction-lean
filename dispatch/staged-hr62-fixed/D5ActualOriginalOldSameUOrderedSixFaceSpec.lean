import D5ActualSpecOpenPresentationAlongIso
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualOriginalOldSameUFunctionalTransportRead
import D5ActualAtlasFiniteIntersectionPreimage

/-! Transfer the actual ordered original six cover to the old Y by
the same named scheme isomorphisms. Every exact nonempty face
retains its actual Spec presentation and its literal Fin6 labels. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSameUOrderedSixCover : Fin 6 → (independentOldRawScheme K).Opens :=
  fun i => nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalSixOrderedAtlas K i)

theorem nativeD5OriginalOldSameUOrderedSixFace_read (s : Finset (Fin 6)) :
    nativeD5OriginalOldSameUOldWindow K
        (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) =
      nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s := by
  let e₁ := (nativeD5IndependentOldActualGraphInput K).independentIso
  let e₂ := nativeToIndependentOldRawIso K
  let U := nativeD5OriginalSixOrderedAtlas K
  change e₁.inv ⁻¹ᵁ (e₂.inv ⁻¹ᵁ (nativeAtlasFiniteIntersection U s)) =
      nativeAtlasFiniteIntersection (fun i => e₁.inv ⁻¹ᵁ (e₂.inv ⁻¹ᵁ (U i))) s
  rw [nativeAtlasFiniteIntersection_preimage e₂.inv U,
    nativeAtlasFiniteIntersection_preimage e₁.inv (fun i => e₂.inv ⁻¹ᵁ (U i))]

def nativeD5OriginalOldSameUOrderedSixFaceSpec (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualSpecOpenPresentation (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s) := by
  let P := nativeD5OriginalFiniteFaceSpecPresentation K s hs
  let Q := (P.alongIso (nativeToIndependentOldRawIso K)).alongIso
    (nativeD5IndependentOldActualGraphInput K).independentIso
  exact (nativeD5OriginalOldSameUOrderedSixFace_read K s) ▸ Q

#print axioms nativeD5OriginalOldSameUOrderedSixFaceSpec
end HigherReconstruction.D5ActualAffine
end
