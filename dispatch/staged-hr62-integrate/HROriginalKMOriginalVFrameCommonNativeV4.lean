import D5GeoKMUniversalOriginalVFrameActualSixthCommon
import HROriginalKMSecondPivotCommon

/-!
The original principal open D(U·P_v) in every true v-frame kernel cut
is the same native affine Scheme Spec OldVDenseU, with the verified
ring read over old v and the reciprocal ring map to the sixth chart.
The old-v scheme square is an actual pullback, not just an
isomorphism of abstract localizations.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalVFrameCommonNative

open W4Universal UniversalResidual ActualOriginalVFrameCommon HROriginalSecondPivotCommon
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

def frameCommonBaseArrow : Spec (.of (ActualOriginalVFrameCut K frame)) ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom (cutCoeff K frame))

def framePrincipalCommonIncl : Spec (.of (Product K frame)) ⟶ Spec (.of (ActualOriginalVFrameCut K frame)) :=
  Spec.map (CommRingCat.ofHom (productRead K frame))

def frameCommonFromOldVDenseUIso : Spec (.of (OldVDenseU K)) ≅ Spec (.of (Product K frame)) where
  hom := Spec.map (equiv K frame).toCommRingCatIso.hom
  inv := Spec.map (equiv K frame).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def frameCommonFromOldVDenseU : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (ActualOriginalVFrameCut K frame)) :=
  (frameCommonFromOldVDenseUIso K frame).hom ≫ framePrincipalCommonIncl K frame

omit [CharZero K] in
theorem frameCommonFromOldVDenseU_open : IsOpenImmersion (frameCommonFromOldVDenseU K frame) := by
  letI : IsOpenImmersion (framePrincipalCommonIncl K frame) :=
    IsOpenImmersion.of_isLocalization (S := Product K frame) (denominator K frame)
  unfold frameCommonFromOldVDenseU
  infer_instance

omit [CharZero K] in
theorem frameCommonFromOldVDenseU_over_old :
    frameCommonFromOldVDenseU K frame ≫ frameCommonBaseArrow K frame = commonToOldV K := by
  have h : (equiv K frame).toRingHom.comp ((productRead K frame).comp (cutCoeff K frame)) =
      (exactOldVDenseURead K).comp (oldVOpen K) := RingHom.ext (equiv_C K frame)
  have h' : ((equiv K frame).toRingHom.comp (productRead K frame)).comp (cutCoeff K frame) =
      (exactOldVDenseURead K).comp (oldVOpen K) := (RingHom.comp_assoc _ _ _).trans h
  change (Spec.map (CommRingCat.ofHom (equiv K frame).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (productRead K frame))) ≫ Spec.map (CommRingCat.ofHom (cutCoeff K frame)) =
      Spec.map (CommRingCat.ofHom ((exactOldVDenseURead K).comp (oldVOpen K)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h']

omit [CharZero K] in
theorem frameCommonFromOldVDenseU_range :
    Set.range (frameCommonFromOldVDenseU K frame).base =
      (↑(PrimeSpectrum.basicOpen (denominator K frame)) : Set (PrimeSpectrum (ActualOriginalVFrameCut K frame))) := by
  let e := frameCommonFromOldVDenseUIso K frame
  have h : Set.range (framePrincipalCommonIncl K frame).base =
      (↑(PrimeSpectrum.basicOpen (denominator K frame)) : Set (PrimeSpectrum (ActualOriginalVFrameCut K frame))) :=
    PrimeSpectrum.localization_away_comap_range (Product K frame) (denominator K frame)
  rw [← h, frameCommonFromOldVDenseU]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.hom.base y, by simpa only [e, Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    have hinv : e.hom.base (e.inv.base y) = y := by
      simp only [← Scheme.comp_base_apply, e.inv_hom_id]
      rfl
    refine ⟨e.inv.base y, ?_⟩
    change ((e.hom ≫ framePrincipalCommonIncl K frame).base) (e.inv.base y) = x
    rw [Scheme.comp_base_apply, hinv]
    exact hy

omit [CharZero K] in
private theorem frameDenominator_reads_original :
    cutCoeff K frame (denomInOldV K) = denominator K frame := by
  simp only [denomInOldV, map_mul, denominator, pSlot, uSlot, originalOldVU]

omit [CharZero K] in
theorem frameCommonFromOldVDenseU_is_preimage :
    Set.range (frameCommonFromOldVDenseU K frame).base =
      (frameCommonBaseArrow K frame).base ⁻¹' Set.range (commonToOldV K).base := by
  rw [frameCommonFromOldVDenseU_range, oldCommon_range]
  ext x
  change denominator K frame ∉ x.asIdeal ↔ cutCoeff K frame (denomInOldV K) ∉ x.asIdeal
  rw [frameDenominator_reads_original]

attribute [local instance] commonToOldV_open frameCommonFromOldVDenseU_open

omit [CharZero K] in
theorem frameCommonFromOldVDenseU_pullback :
    IsPullback (frameCommonFromOldVDenseU K frame) (𝟙 _) (frameCommonBaseArrow K frame) (commonToOldV K) := by
  let e := IsOpenImmersion.isoOfRangeEq (frameCommonFromOldVDenseU K frame)
    (pullback.fst (frameCommonBaseArrow K frame) (commonToOldV K)) (by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      exact frameCommonFromOldVDenseU_is_preimage K frame)
  have h₁ : e.hom ≫ pullback.fst (frameCommonBaseArrow K frame) (commonToOldV K) =
      frameCommonFromOldVDenseU K frame := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h₂ : e.hom ≫ pullback.snd (frameCommonBaseArrow K frame) (commonToOldV K) = 𝟙 _ := by
    rw [← cancel_mono (commonToOldV K), Category.assoc, ← pullback.condition, ← Category.assoc,
      h₁, frameCommonFromOldVDenseU_over_old, Category.id_comp]
  exact IsPullback.of_iso_pullback
    ⟨(frameCommonFromOldVDenseU_over_old K frame).trans (Category.id_comp _).symm⟩ e h₁ h₂

#print axioms frameCommonFromOldVDenseU_open
#print axioms frameCommonFromOldVDenseU_over_old
#print axioms frameCommonFromOldVDenseU_range
#print axioms frameCommonFromOldVDenseU_is_preimage
#print axioms frameCommonFromOldVDenseU_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalVFrameCommonNative
