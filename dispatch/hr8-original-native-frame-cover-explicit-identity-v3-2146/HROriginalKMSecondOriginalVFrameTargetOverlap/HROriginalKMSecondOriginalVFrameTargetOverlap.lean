import HROriginalKMSecondOriginalVFramePairLanding
import HROriginalKMPullbackTransportInv

/-!
The actual large overlap of an arbitrary standard frame and two named
pivot charts is a pullback over the *named* pivot, not only over the
arbitrary frame.  This is the target-local input for open immersion.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameTargetOverlap

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondVAtlasPairs
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalSecondOriginalVFrameReadRefinement HROriginalSecondOriginalVFramePairLanding

theorem frameUnion_eq_namedUnion (frame : Fin 4 → Bool) (i j : Fin 5) :
    originalVArbitraryTripleSlots frame i j = actualOriginalVChangingSlots frame i ∪ slotBand i j := by
  ext k
  simp only [originalVArbitraryTripleSlots, Finset.mem_union, slotBand_iff, actualOriginalVChangingSlots_mem]
  by_cases hi : k.castSucc < i <;> by_cases hj : k.castSucc < j <;>
    cases frame k <;> simp [actualOriginalVFrameOfPivot, hi, hj]

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

def sourceWideIsoNamed (i : Fin 5) (J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame i ⊆ J) :
    Spec (.of (OriginalFrameSlotOpen K frame J)) ≅ Spec (.of (SwitchedPivot K i J)) where
  hom := Spec.map (actualOriginalVFrameLargerPivotTransition K frame i J hL).toCommRingCatIso.inv
  inv := Spec.map (actualOriginalVFrameLargerPivotTransition K frame i J hL).toCommRingCatIso.hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

theorem sourceWideRefinesNamedSmall (i : Fin 5) (J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame i ⊆ J) :
    (sourceWideIsoNamed K frame i J hL).hom ≫ restrictArrow K i (actualOriginalVChangingSlots frame i) J hL =
      originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i) J hL ≫
        (originalVFramePatchIsoPivot K frame i).hom := by
  let L := actualOriginalVChangingSlots frame i
  let e := actualOriginalVFrameLargerPivotTransition K frame i J hL
  let e₀ := actualOriginalVFramePivotTransition K frame i
  have h : e.symm.toRingHom.comp (replaceSlotOpen K i L J hL) =
      (originalFrameSlotRestrict K frame L J hL).comp e₀.symm.toRingHom := by
    apply RingHom.ext
    intro a
    apply e.injective
    change e (e.symm (replaceSlotOpen K i L J hL a)) =
      e (originalFrameSlotRestrict K frame L J hL (e₀.symm a))
    rw [RingEquiv.apply_symm_apply]
    have he := DFunLike.congr_fun (actualOriginalVFrameLargerPivotTransition_refines K frame i J hL) (e₀.symm a)
    change e (actualOriginalVFrameLargerCutRefinement K frame L J hL (e₀.symm a)) =
      actualOriginalVNamedPivotRefinement K i L J hL (e₀ (e₀.symm a)) at he
    rw [← nativeFrameRefinement_reads_original, ← nativeNamedRefinement_reads_original,
      RingEquiv.apply_symm_apply] at he
    exact he.symm
  simp only [sourceWideIsoNamed, originalVFramePatchIsoPivot, originalFrameSlotMap, restrictArrow, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

omit [CharZero K] in
private theorem namedSlot_union_pullback (i : Fin 5) (L B J : Finset (Fin 4))
    (h : J = L ∪ B) (hL : L ⊆ J) (hB : B ⊆ J) :
    IsPullback (restrictArrow K i L J hL) (restrictArrow K i B J hB) (pivotOpen K i L) (pivotOpen K i B) := by
  subst J
  exact actual_pivot_union_pullback K i L B

theorem originalFramePair_toPivot_pullback (i j : Fin 5) :
    IsPullback
      (originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i)
        (originalVArbitraryTripleSlots frame i j) Finset.subset_union_left)
      (originalFramePairToNamed K frame i j)
      (originalVFramePatchToPivot K frame i) (vAtlasF K i j) := by
  let L := actualOriginalVChangingSlots frame i
  let B := slotBand i j
  let J := originalVArbitraryTripleSlots frame i j
  have hU : J = L ∪ B := frameUnion_eq_namedUnion frame i j
  have hL : L ⊆ J := Finset.subset_union_left
  have hB : B ⊆ J := hU.symm ▸ Finset.subset_union_right
  refine HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackTransportInv.pullback_transport_from_inverse
    (namedSlot_union_pullback K i L B J hU hL hB)
    (sourceWideIsoNamed K frame i J hL) (originalVFramePatchIsoPivot K frame i) (Iso.refl _) (Iso.refl _)
    (sourceWideRefinesNamedSmall K frame i J hL) ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    simp only [sourceWideIsoNamed, restrictArrow, originalFramePairToNamed,
      HROriginalSecondOriginalVNamedBridge.fromNamedPivotToLargerFrame, ← Spec.map_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id]
    rfl
  · exact (Category.id_comp (pivotOpen K i B)).trans (Category.comp_id (vAtlasF K i j)).symm

#print axioms frameUnion_eq_namedUnion
#print axioms sourceWideRefinesNamedSmall
#print axioms originalFramePair_toPivot_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameTargetOverlap
