import D5GeoKMOriginalValuationPair
import HROriginalKMPublishedCompletedRawFiveGenerators

/-! Choose a frame in the actual 2×16 original graph atlas from the
five projective field points, using only the indicated valuation
comparison. The first slot is none and the four residual slots are
some j, exactly as the original frame marking. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HROriginalRawAmbientFiveFlip HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HigherReconstruction.D5Contact.HROriginalValuationPair
universe u v
variable {V : Type u} {F : Type v} [CommRing V] [Field F]

theorem actualOriginalFiveValuationFrame (ι : V →+* F)
    (valuation : ∀ a : F, a ≠ 0 → (∃ r : V, ι r = a) ∨ (∃ r : V, ι r = a⁻¹))
    (x y : Option (Fin 4) → F) (h : ∀ j, x j ≠ 0 ∨ y j ≠ 0) :
    ∃ a : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex, ∃ z : Option (Fin 4) → V,
      ∀ j, pairChartRead ι (x j) (y j) (frameMarks ⟨a.1, a.2⟩ j) (z j) := by
  obtain ⟨m, z, hz⟩ := coordinateFamily_exists ι valuation x y h
  refine ⟨(m none, fun j => m (some j)), z, ?_⟩
  intro j
  cases j with
  | none => exact hz none
  | some j => exact hz (some j)

#print axioms actualOriginalFiveValuationFrame
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
