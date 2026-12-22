import HROriginalKMSecondOriginalVFrameOpen

/-!
All sixteen original v standard-frame kernel cuts form a genuine
native open cover of the same named five-pivot scheme.  The covering
witness is the matching named standard frame; it changes no projective
slots, and its corresponding restriction in the target is the unit
localization.  This records the actual sixteen-chart cover, not yet
the independent projective-ambient closure comparison.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameAllCover

open W4Universal UniversalResidual HROriginalSecondPivotUnion
open HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameLanding
open HROriginalSecondOriginalVFrameIntoAtlas HROriginalSecondOriginalVFrameOpen
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem matchingOriginalVFrame_changes_no_slots (i : Fin 5) :
    actualOriginalVChangingSlots (actualOriginalVFrameOfPivot i) i = ∅ := by
  ext k
  simp [actualOriginalVChangingSlots_mem]

omit [CharZero K] in
theorem matchingOriginalVFrame_pivot_range (i : Fin 5) :
    Set.range (pivotOpen K i (actualOriginalVChangingSlots (actualOriginalVFrameOfPivot i) i)).base =
      Set.univ := by
  rw [matchingOriginalVFrame_changes_no_slots]
  have hr : Set.range (pivotOpen K i ∅).base =
      (↑(PrimeSpectrum.basicOpen (pivotSwitchDenominator K i ∅)) : Set (PrimeSpectrum (EAt K i))) :=
    PrimeSpectrum.localization_away_comap_range (SwitchedPivot K i ∅) (pivotSwitchDenominator K i ∅)
  have hD : pivotSwitchDenominator K i ∅ = 1 := by
    simp [pivotSwitchDenominator, switchDenominator]
  rw [hr, hD]
  simp

theorem originalVAllFrames_cover (x : vOriginalGlued K) :
    ∃ (frame : Fin 4 → Bool) (y : originalVFrameScheme K frame),
      (originalVFrameIntoAtlas K frame).base y = x := by
  obtain ⟨i, y, hy⟩ := vOriginalCover K x
  let frame := actualOriginalVFrameOfPivot i
  let e := originalVFramePatchIsoPivot K frame i
  have hY : y ∈ Set.range (pivotOpen K i (actualOriginalVChangingSlots frame i)).base := by
    rw [matchingOriginalVFrame_pivot_range]
    trivial
  obtain ⟨w, hw⟩ := hY
  have he : e.hom.base (e.inv.base w) = w := by
    rw [← Scheme.comp_base_apply, e.inv_hom_id]
    rfl
  have hTo : (originalVFramePatchToPivot K frame i).base (e.inv.base w) = y := by
    change (e.hom ≫ pivotOpen K i (actualOriginalVChangingSlots frame i)).base (e.inv.base w) = y
    rw [Scheme.comp_base_apply, he]
    exact hw
  refine ⟨frame, (originalVFramePatchIncl K frame i).base (e.inv.base w), ?_⟩
  calc
    _ = (originalVFramePatchLanding K frame i).base (e.inv.base w) :=
      (frameLanding_eval K frame i (e.inv.base w)).symm
    _ = _ := by
      rw [originalVFramePatchLanding, Scheme.comp_base_apply]
      exact (congrArg (fun t : vAtlasChart K i => (vOriginalIncl K i).base t) hTo).trans hy

def originalVAllFramesOpenCover : Scheme.OpenCover (vOriginalGlued K) :=
  Scheme.Cover.mkOfCovers (Fin 4 → Bool) (originalVFrameScheme K) (originalVFrameIntoAtlas K)
    (originalVAllFrames_cover K) (originalVFrameIntoAtlas_isOpenImmersion K)

#print axioms matchingOriginalVFrame_changes_no_slots
#print axioms matchingOriginalVFrame_pivot_range
#print axioms originalVAllFrames_cover
#print axioms originalVAllFramesOpenCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameAllCover
