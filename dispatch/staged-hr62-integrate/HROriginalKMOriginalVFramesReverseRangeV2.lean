import HROriginalKMSecondOriginalVFrameTargetPullback
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Reduce reverse overlap containment of the genuine normalized V
frames to their actual two restrictions into the very same named
pivot chart. No equality of point coordinates is inferred from
different copies of pivots. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVFramesReverseRange

open W4Universal UniversalResidual
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalSecondOriginalVFrameLanding HROriginalSecondOriginalVFrameIntoAtlas HROriginalSecondOriginalVFrameTargetPullback
open HROriginalSecondVAtlasGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalVSwitchedToWhole (f : Fin 4 → Bool) (i : Fin 5) :
    Spec (CommRingCat.of (SwitchedPivot K i (actualOriginalVChangingSlots f i))) ⟶ originalVFrameScheme K f :=
  (originalVFramePatchIsoPivot K f i).inv ≫ originalVFramePatchIncl K f i

def originalVSwitchedToNamed (f : Fin 4 → Bool) (i : Fin 5) :
    Spec (CommRingCat.of (SwitchedPivot K i (actualOriginalVChangingSlots f i))) ⟶ Spec (CommRingCat.of (EAt K i)) :=
  Spec.map (CommRingCat.ofHom (openSwitchedPivot K i (actualOriginalVChangingSlots f i)))

private theorem originalVSwitchedToWhole_reads (f : Fin 4 → Bool) (i : Fin 5) :
    (originalVFramePatchIsoPivot K f i).hom ≫ originalVSwitchedToWhole K f i = originalVFramePatchIncl K f i := by
  rw [originalVSwitchedToWhole, Iso.hom_inv_id_assoc]

private theorem normalizedV_patches_same_named_point {f g : Fin 4 → Bool} (i : Fin 5)
    (x : originalVFramePatch K f i) (y : originalVFramePatch K g i)
    (h : (originalVFrameIntoAtlas K f).base ((originalVFramePatchIncl K f i).base x) =
      (originalVFrameIntoAtlas K g).base ((originalVFramePatchIncl K g i).base y)) :
    (originalVFramePatchToPivot K f i).base x = (originalVFramePatchToPivot K g i).base y := by
  letI := vOriginalIncl_open K i
  apply (vOriginalIncl K i).isOpenEmbedding.injective
  change (vOriginalIncl K i).base ((originalVFramePatchToPivot K f i).base x) =
    (vOriginalIncl K i).base ((originalVFramePatchToPivot K g i).base y)
  rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply]
  change (originalVFramePatchLanding K f i).base x = (originalVFramePatchLanding K g i).base y
  rw [← originalVFrameIntoAtlas_on_patch, ← originalVFrameIntoAtlas_on_patch,
    Scheme.comp_base_apply, Scheme.comp_base_apply]
  exact h

theorem originalVFrames_reverse_from_named (f g : Fin 4 → Bool)
    (readNamed : ∀ (i : Fin 5)
      (z : Spec (CommRingCat.of (SwitchedPivot K i (actualOriginalVChangingSlots f i))))
      (w : Spec (CommRingCat.of (SwitchedPivot K i (actualOriginalVChangingSlots g i)))),
      (originalVSwitchedToNamed K f i).base z = (originalVSwitchedToNamed K g i).base w →
      (originalVSwitchedToWhole K f i).base z ∈
        PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f (originalVFrameDiff f g)))
    (x : originalVFrameScheme K f) (y : originalVFrameScheme K g)
    (h : (originalVFrameIntoAtlas K f).base x = (originalVFrameIntoAtlas K g).base y) :
    x ∈ PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f (originalVFrameDiff f g)) := by
  obtain ⟨i, w, hw⟩ := vOriginalCover K ((originalVFrameIntoAtlas K f).base x)
  have hx : x ∈ Set.range (originalVFramePatchIncl K f i).base := by
    rw [framePatch_range_preimage_of_named]
    exact ⟨w, hw⟩
  have hy : y ∈ Set.range (originalVFramePatchIncl K g i).base := by
    rw [framePatch_range_preimage_of_named]
    exact ⟨w, hw.trans h⟩
  obtain ⟨xx, hxx⟩ := hx
  obtain ⟨yy, hyy⟩ := hy
  have hxy : (originalVFramePatchToPivot K f i).base xx = (originalVFramePatchToPivot K g i).base yy := by
    apply normalizedV_patches_same_named_point K i xx yy
    rw [hxx, hyy, h]
  have h' : (originalVSwitchedToNamed K f i).base ((originalVFramePatchIsoPivot K f i).hom.base xx) =
      (originalVSwitchedToNamed K g i).base ((originalVFramePatchIsoPivot K g i).hom.base yy) := by
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply]
    exact hxy
  have hh := readNamed i ((originalVFramePatchIsoPivot K f i).hom.base xx)
    ((originalVFramePatchIsoPivot K g i).hom.base yy) h'
  rw [← Scheme.comp_base_apply, originalVSwitchedToWhole_reads, hxx] at hh
  exact hh

#print axioms originalVFrames_reverse_from_named

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVFramesReverseRange
