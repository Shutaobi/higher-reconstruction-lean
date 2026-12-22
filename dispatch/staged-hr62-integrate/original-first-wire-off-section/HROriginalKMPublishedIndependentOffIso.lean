import HROriginalKMPublishedIndependentCompleted
import HROriginalKMOriginalCompletedOffSectionSupport

/-! The same whole off-section isomorphism holds on the independently
constructed published completed X_c. This transport is along the
actual contraction readback, not an unspecified scheme isomorphism. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentOffIso
open HROriginalPublishedIndependentCompleted HROriginalCompletedOffSectionIso HROriginalKMSixCompletedContraction
universe u
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedIndependentCompleted_offSection_isIso :
    IsIso ((publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedOffSectionOpen c) := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  let p := publishedIndependentCompletedContraction K c i hi
  let U := originalCompletedOffSectionOpen c
  have h : IsIso ((e.hom ≫ p) ∣_ U) := by
    change IsIso (((nativeToPublishedIndependentCompleted K c i hi).hom ≫
      publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedOffSectionOpen c)
    rw [nativeToPublishedIndependentCompleted_reads_contraction]
    exact originalSixCompleted_contraction_offSection_isIso c i hi
  rw [morphismRestrict_comp] at h
  letI : IsIso ((e.hom ∣_ p ⁻¹ᵁ U) ≫ (p ∣_ U)) := h
  letI : IsIso (e.hom ∣_ p ⁻¹ᵁ U) := by
    rw [← (isPullback_morphismRestrict e.hom (p ⁻¹ᵁ U)).isoPullback_hom_fst]
    infer_instance
  change IsIso (p ∣_ U)
  rw [← IsIso.inv_hom_id_assoc (e.hom ∣_ p ⁻¹ᵁ U) (p ∣_ U)]
  infer_instance

#print axioms publishedIndependentCompleted_offSection_isIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentOffIso
