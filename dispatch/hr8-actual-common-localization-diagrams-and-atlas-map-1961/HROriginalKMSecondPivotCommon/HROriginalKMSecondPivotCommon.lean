import HROriginalKMSecondPivotCommonReadSquare

/-! Exact original pivot pullback, now finished separately from the two literal localization objects and their coefficient read. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

open W4Universal UniversalResidual HROriginalSecondPivotSpec

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] commonToOldV_open commonToPivot_open

def pivotCommonPullbackIso (r : Fin 5) :
    Spec (.of (OldVDenseU K)) ≅ pullback (pivotToV K r) (commonToOldV K) :=
  IsOpenImmersion.isoOfRangeEq (commonToPivot K r) (pullback.fst (pivotToV K r) (commonToOldV K)) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact pivotCommon_is_actual_preimage K r)

theorem pivotCommonPullbackIso_fst (r : Fin 5) :
    (pivotCommonPullbackIso K r).hom ≫ pullback.fst (pivotToV K r) (commonToOldV K) =
      commonToPivot K r :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem pivotCommonPullbackIso_snd (r : Fin 5) :
    (pivotCommonPullbackIso K r).hom ≫ pullback.snd (pivotToV K r) (commonToOldV K) = 𝟙 _ := by
  rw [← cancel_mono (commonToOldV K), Category.assoc, ← pullback.condition]
  rw [← Category.assoc, pivotCommonPullbackIso_fst, pivotCommon_reads_original_v, Category.id_comp]

theorem pivotCommon_original_pullback (r : Fin 5) :
    IsPullback (commonToPivot K r) (𝟙 _) (pivotToV K r) (commonToOldV K) := by
  refine (IsPullback.of_hasPullback (pivotToV K r) (commonToOldV K)).of_iso
    (pivotCommonPullbackIso K r).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← pivotCommonPullbackIso_fst K r]
  · have h₀ := congrArg (fun k => (pivotCommonPullbackIso K r).inv ≫ k) (pivotCommonPullbackIso_snd K r)
    have h₁ : pullback.snd (pivotToV K r) (commonToOldV K) = (pivotCommonPullbackIso K r).inv := by
      simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] using h₀
    simp [h₁]
  · simp
  · simp

#print axioms pivotCommonPullbackIso_fst
#print axioms pivotCommonPullbackIso_snd
#print axioms pivotCommon_original_pullback

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon
