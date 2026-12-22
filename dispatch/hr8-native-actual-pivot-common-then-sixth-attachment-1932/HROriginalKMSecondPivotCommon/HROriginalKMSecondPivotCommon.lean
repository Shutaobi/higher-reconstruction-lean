import HROriginalKMSecondPivotSpec
import D5GeoKMUniversalSixthActualCommonSpecOpens

/-!
# Every actual v pivot restricts to the same original v/sixth common

The residual chart indexed by r is pulled to the original base open D(Pv·U).
Its designated principal denominator is literally the pullback of Pv·U.
The existing exact normalized ring read then reconstructs the same
Spec OldVDenseU as a scheme pullback, not just as an isomorphic ring.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

open W4Universal UniversalResidual
open HROriginalSecondPivotSpec

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

def denomInOldV : OldVChart K := oldVProduct K * originalOldVU K

private theorem oldCommon_isLocalization : IsLocalization.Away (denomInOldV K) (OldVDenseU K) :=
  IsLocalization.Away.mul' (OldVDense K) (OldVDenseU K) (oldVProduct K) (originalOldVU K)

def commonToOldV : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom ((exactOldVDenseURead K).comp (oldVOpen K)))

private instance : IsOpenImmersion (commonToOldV K) := by
  letI := oldCommon_isLocalization K
  exact IsOpenImmersion.of_isLocalization (S := OldVDenseU K) (denomInOldV K)

def commonToPivot (r : Fin 5) : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (EAt K r)) :=
  Spec.map (CommRingCat.ofHom
    ((sixthPivotToOldCommonEquiv K r).toRingHom.comp (sixthPivotDoubleRead K r)))

private def commonPivotIso (r : Fin 5) :
    Spec (.of (OldVDenseU K)) ≅ Spec (.of (SixthPivotDoubleOpen K r)) where
  hom := Spec.map (sixthPivotToOldCommonEquiv K r).toCommRingCatIso.hom
  inv := Spec.map (sixthPivotToOldCommonEquiv K r).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

private theorem commonFactor (r : Fin 5) :
    commonToPivot K r = (commonPivotIso K r).hom ≫ universalSixthPivotOpenArrow K r := by
  simp only [commonToPivot, commonPivotIso, universalSixthPivotOpenArrow, ← Spec.map_comp,
    CommRingCat.ofHom_comp]

private instance (r : Fin 5) : IsOpenImmersion (commonToPivot K r) := by
  rw [commonFactor]
  letI := universalSixthPivotOpenArrow_isOpenImmersion K r
  infer_instance

theorem pivotDenominator_is_actual_base_read (r : Fin 5) :
    oldToResidual K r (denomInOldV K) = sixthPivotDenominator K r := by
  unfold denomInOldV oldVProduct originalOldVU sixthPivotDenominator sixthPivotNativeU
  rw [map_mul, oldToResidual_C, oldToResidual_C]

theorem pivotCommon_reads_original_v (r : Fin 5) :
    commonToPivot K r ≫ pivotToV K r = commonToOldV K := by
  have h : ((sixthPivotToOldCommonEquiv K r).toRingHom.comp (sixthPivotDoubleRead K r)).comp
      (oldToResidual K r) = (exactOldVDenseURead K).comp (oldVOpen K) := by
    apply RingHom.ext
    intro a
    change sixthPivotToOldCommonEquiv K r
      (sixthPivotFromDenseRead K r (residualOpen K r (oldToResidual K r a))) =
      exactOldVDenseURead K (oldVOpen K a)
    rw [sixthPivotToOldCommonEquiv_read]
    change exactOldVDenseURead K (residualDenseToOld K r (residualOpen K r (oldToResidual K r a))) = _
    rw [residualDenseToOld_read]
    exact congrArg (exactOldVDenseURead K) (DFunLike.congr_fun (oldV_all_residual_comp K r) a)
  simp only [commonToPivot, pivotToV, commonToOldV, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

private theorem oldCommon_range :
    Set.range (commonToOldV K).base =
      (↑(PrimeSpectrum.basicOpen (denomInOldV K)) : Set (PrimeSpectrum (OldVChart K))) := by
  letI := oldCommon_isLocalization K
  exact PrimeSpectrum.localization_away_comap_range (OldVDenseU K) (denomInOldV K)

private theorem pivotCommon_range (r : Fin 5) :
    Set.range (commonToPivot K r).base =
      (↑(PrimeSpectrum.basicOpen (sixthPivotDenominator K r)) : Set (PrimeSpectrum (EAt K r))) := by
  have h := universalSixthPivotOpenArrow_range K r
  rw [← h, commonFactor]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(commonPivotIso K r).hom.base y, by simpa only [Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    have hinv : (commonPivotIso K r).hom.base ((commonPivotIso K r).inv.base y) = y := by
      simp only [← Scheme.comp_base_apply, Iso.inv_hom_id]
    refine ⟨(commonPivotIso K r).inv.base y, ?_⟩
    rw [Scheme.comp_base_apply, hinv]
    exact hy

theorem pivotCommon_is_actual_preimage (r : Fin 5) :
    Set.range (commonToPivot K r).base =
      (pivotToV K r).base ⁻¹' Set.range (commonToOldV K).base := by
  rw [pivotCommon_range, oldCommon_range]
  ext x
  change sixthPivotDenominator K r ∉ x.asIdeal ↔ oldToResidual K r (denomInOldV K) ∉ x.asIdeal
  rw [pivotDenominator_is_actual_base_read]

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

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

#print axioms pivotDenominator_is_actual_base_read
#print axioms pivotCommon_reads_original_v
#print axioms pivotCommon_is_actual_preimage
#print axioms pivotCommonPullbackIso_fst
#print axioms pivotCommonPullbackIso_snd
#print axioms pivotCommon_original_pullback
