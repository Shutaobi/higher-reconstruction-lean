import HROriginalKMOriginalVGraphRawTriple

/-!
The original affine graph cut in every raw v standard frame forms a
genuine cartesian square over each actual ambient slot restriction.
The proof uses the actual quotient map and the same denominator in its
spectrum; it does not require a library assertion of arbitrary base
change of schematic closures.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphAmbientSquare

open W4Universal UniversalResidual
open HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientNativeOpens
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalKMOriginalVGraphAmbientRead
universe u
variable (K : Type u) [Field K]
variable (f : Frame)

theorem graphFrameSlotInclusion_open (J : Finset (Fin 4)) : IsOpenImmersion (originalFrameSlotIncl K f J) :=
  IsOpenImmersion.of_isLocalization (S := OriginalFrameSlotOpen K f J) (originalFrameSlotDenominator K f J)

private theorem graphFrameSlotInclusion_range (J : Finset (Fin 4)) :
    Set.range (originalFrameSlotIncl K f J).base =
      (↑(PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f J)) : Set (PrimeSpectrum (ActualOriginalVFrameCut K f))) :=
  PrimeSpectrum.localization_away_comap_range (OriginalFrameSlotOpen K f J) (originalFrameSlotDenominator K f J)

attribute [local instance] graphFrameSlotInclusion_open nativeAmbientIncl_open

theorem graphFrameSlotInclusion_empty_iso : IsIso (originalFrameSlotIncl K f ∅) := by
  have hR : Set.range (originalFrameSlotIncl K f ∅).base =
      Set.range (𝟙 (originalVFrameScheme K f)).base := by
    rw [graphFrameSlotInclusion_range]
    have hd : originalFrameSlotDenominator K f ∅ = 1 := by
      simp [originalFrameSlotDenominator, switchDenominator]
    rw [hd]
    change (↑(PrimeSpectrum.basicOpen (1 : ActualOriginalVFrameCut K f)) :
      Set (PrimeSpectrum (ActualOriginalVFrameCut K f))) = Set.range id
    simp
  let e := IsOpenImmersion.isoOfRangeEq (originalFrameSlotIncl K f ∅) (𝟙 (originalVFrameScheme K f)) hR
  have he : e.hom = originalFrameSlotIncl K f ∅ := by
    simpa only [Category.comp_id] using
      (IsOpenImmersion.isoOfRangeEq_hom_fac (originalFrameSlotIncl K f ∅) (𝟙 (originalVFrameScheme K f)) hR)
  rw [← he]
  infer_instance

def graphFrameToRawAmbient : originalVFrameScheme K f ⟶ nativeAmbientChart K :=
  Spec.map (CommRingCat.ofHom (ActualGraphCut.cutRead (actualOriginalVFrameRead K f)))

theorem graphFrameToRawAmbient_slot_preimage (J : Finset (Fin 4)) :
    Set.range (originalFrameSlotIncl K f J).base =
      (graphFrameToRawAmbient K f).base ⁻¹' Set.range (nativeAmbientIncl K J).base := by
  rw [graphFrameSlotInclusion_range, nativeAmbientIncl_range]
  ext x
  change originalFrameSlotDenominator K f J ∉ x.asIdeal ↔
    ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (switchDenominator K J) ∉ x.asIdeal
  rfl

variable [CharZero K]

def graphSlotToRawAmbient (J : Finset (Fin 4)) :
    Spec (.of (OriginalFrameSlotOpen K f J)) ⟶ nativeAmbientSlotScheme K J :=
  Spec.map (CommRingCat.ofHom (originalGraphLocalizedAmbientRead K f J))

theorem graphFrameSlot_over_rawAmbient (J : Finset (Fin 4)) :
    originalFrameSlotIncl K f J ≫ graphFrameToRawAmbient K f =
      graphSlotToRawAmbient K f J ≫ nativeAmbientIncl K J := by
  have hRing : (originalFrameSlotRing K f J).comp (ActualGraphCut.cutRead (actualOriginalVFrameRead K f)) =
      (originalGraphLocalizedAmbientRead K f J).comp (ambientOpen K J) := by
    ext a
    exact (originalGraphLocalizedAmbientRead_original K f J a).symm
  simp only [originalFrameSlotIncl, graphFrameToRawAmbient, graphSlotToRawAmbient, nativeAmbientIncl,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hRing]

theorem graphFrameSlot_actual_pullback (J : Finset (Fin 4)) :
    IsPullback (originalFrameSlotIncl K f J) (graphSlotToRawAmbient K f J)
      (graphFrameToRawAmbient K f) (nativeAmbientIncl K J) := by
  let p := graphFrameToRawAmbient K f
  let g := nativeAmbientIncl K J
  let e := IsOpenImmersion.isoOfRangeEq (originalFrameSlotIncl K f J) (pullback.fst p g) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact graphFrameToRawAmbient_slot_preimage K f J)
  have h₁ : e.hom ≫ pullback.fst p g = originalFrameSlotIncl K f J :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hComm : originalFrameSlotIncl K f J ≫ p = graphSlotToRawAmbient K f J ≫ g :=
    graphFrameSlot_over_rawAmbient K f J
  have h₂ : e.hom ≫ pullback.snd p g = graphSlotToRawAmbient K f J := by
    rw [← cancel_mono g, Category.assoc, ← pullback.condition, ← Category.assoc, h₁, hComm]
  exact IsPullback.of_iso_pullback ⟨hComm⟩ e h₁ h₂

#print axioms graphFrameSlotInclusion_empty_iso
#print axioms graphFrameToRawAmbient_slot_preimage
#print axioms graphFrameSlot_over_rawAmbient
#print axioms graphFrameSlot_actual_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphAmbientSquare
