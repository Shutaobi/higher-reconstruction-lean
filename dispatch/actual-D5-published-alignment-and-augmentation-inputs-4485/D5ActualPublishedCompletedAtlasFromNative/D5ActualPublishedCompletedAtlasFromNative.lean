import D5ActualPublishedCentralOrderedAtlas
import D5ActualOriginalCompletedOrderedAtlas

/-! Each published completed open is the inverse of the literally
same labelled native open under the actual fixed comparison iso.
This relates the native actual augmented row to the independent
completed scheme, without replacing it by that native carrier. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedGlued
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedAtlas_eq_inverseNative (a : Fin 6) :
    nativeD5PublishedCompletedOrderedAtlas K c i hi a =
      nativeActualInverseAtlas (nativeToPublishedIndependentCompleted K c i hi).inv
        (nativeD5CompletedSixOrderedAtlas K c i hi) a := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  let j := originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)
  apply SetLike.coe_injective
  ext x
  change x ∈ Set.range (j ≫ e.hom).base ↔ e.inv.base x ∈ Set.range j.base
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have h := congrArg e.inv.base hy
    rw [Scheme.comp_base_apply, ← Scheme.comp_base_apply e.hom e.inv] at h
    rw [Iso.hom_inv_id] at h
    exact h
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [Scheme.comp_base_apply, hy, ← Scheme.comp_base_apply, Iso.inv_hom_id]
    rfl

#print axioms nativeD5PublishedCompletedAtlas_eq_inverseNative
end HigherReconstruction.D5ActualAffine
end
