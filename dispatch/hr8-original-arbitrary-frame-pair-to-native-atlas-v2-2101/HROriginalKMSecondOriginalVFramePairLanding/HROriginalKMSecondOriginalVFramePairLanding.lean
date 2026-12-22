import HROriginalKMSecondOriginalVNamedBridgeNative
import HROriginalKMSecondOriginalVFrameLanding

/-!
On the actual native intersection of any two selected opens of an
arbitrary v frame, the two chart landings factor through the original
named pair with exactly its own transition. This proves compatibility
of the original finite open cover without an arbitrary cocycle input.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFramePairLanding

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalSecondOriginalVNamedBridge HROriginalSecondOriginalVNamedBridgeNative HROriginalSecondOriginalVFrameLanding
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

private theorem pairBand_inFrameUnion (i j : Fin 5) : slotBand i j ⊆ originalVArbitraryTripleSlots frame i j := by
  by_cases h : i ≤ j
  · rw [slotBand_of_le _ _ h]
    exact actualOriginalVFrameNamedSlots_subset_triple frame i j h
  · have h' : j ≤ i := le_of_not_ge h
    rw [slotBand_symm i j, slotBand_of_le _ _ h']
    change changingSlots j i ⊆ actualOriginalVChangingSlots frame i ∪ actualOriginalVChangingSlots frame j
    rw [Finset.union_comm]
    exact actualOriginalVFrameNamedSlots_subset_triple frame j i h'

private theorem pairBand_rev_inFrameUnion (i j : Fin 5) : slotBand j i ⊆ originalVArbitraryTripleSlots frame i j := by
  rw [slotBand_symm j i]
  exact pairBand_inFrameUnion frame i j

abbrev originalFramePairOpen (i j : Fin 5) : Scheme.{u} :=
  Spec (.of (OriginalFrameSlotOpen K frame (originalVArbitraryTripleSlots frame i j)))

def originalFramePairToNamed (i j : Fin 5) : originalFramePairOpen K frame i j ⟶ vAtlasPair K i j :=
  Spec.map (CommRingCat.ofHom (fromNamedPivotToLargerFrame K frame i (slotBand i j)
    (originalVArbitraryTripleSlots frame i j) Finset.subset_union_left (pairBand_inFrameUnion frame i j)))

theorem originalFramePairToNamed_reads_left (i j : Fin 5) :
    originalFramePairToNamed K frame i j ≫ vAtlasF K i j =
      originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i)
        (originalVArbitraryTripleSlots frame i j) Finset.subset_union_left ≫ originalVFramePatchToPivot K frame i := by
  exact fromNamedPivotToLargerFrame_reads_scheme K frame i (slotBand i j)
    (originalVArbitraryTripleSlots frame i j) Finset.subset_union_left (pairBand_inFrameUnion frame i j)

theorem originalFramePairToNamed_reads_right (i j : Fin 5) :
    originalFramePairToNamed K frame i j ≫ vAtlasT K i j ≫ vAtlasF K j i =
      originalFrameSlotMap K frame (actualOriginalVChangingSlots frame j)
        (originalVArbitraryTripleSlots frame i j) Finset.subset_union_right ≫ originalVFramePatchToPivot K frame j := by
  let J := originalVArbitraryTripleSlots frame i j
  have h : originalFramePairToNamed K frame i j ≫ vAtlasT K i j =
      Spec.map (CommRingCat.ofHom (fromNamedPivotToLargerFrame K frame j (slotBand j i)
        J Finset.subset_union_right (pairBand_rev_inFrameUnion frame i j))) := by
    simp only [originalFramePairToNamed, vAtlasT, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun m => Spec.map (CommRingCat.ofHom m))
      (fromNamedPivotToLargerFrame_reads_pair K frame i j J Finset.subset_union_left Finset.subset_union_right
        (pairBand_inFrameUnion frame i j) (pairBand_rev_inFrameUnion frame i j))
  rw [← Category.assoc, h]
  exact fromNamedPivotToLargerFrame_reads_scheme K frame j (slotBand j i) J
    Finset.subset_union_right (pairBand_rev_inFrameUnion frame i j)

theorem originalFramePairLanding_agrees (i j : Fin 5) :
    originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i) (originalVArbitraryTripleSlots frame i j)
      Finset.subset_union_left ≫ originalVFramePatchLanding K frame i =
    originalFrameSlotMap K frame (actualOriginalVChangingSlots frame j) (originalVArbitraryTripleSlots frame i j)
      Finset.subset_union_right ≫ originalVFramePatchLanding K frame j := by
  have h : vAtlasT K i j ≫ vAtlasF K j i ≫ vOriginalIncl K j =
      vAtlasF K i j ≫ vOriginalIncl K i :=
    (vOriginalGlueData K).glue_condition (ULift.up i) (ULift.up j)
  calc
    _ = originalFramePairToNamed K frame i j ≫ vAtlasF K i j ≫ vOriginalIncl K i := by
      simp only [originalVFramePatchLanding, ← Category.assoc, originalFramePairToNamed_reads_left]
    _ = originalFramePairToNamed K frame i j ≫ vAtlasT K i j ≫ vAtlasF K j i ≫ vOriginalIncl K j := by
      rw [h]
    _ = _ := by
      simpa only [Category.assoc, originalVFramePatchLanding] using
        congrArg (fun m => m ≫ vOriginalIncl K j) (originalFramePairToNamed_reads_right K frame i j)

#print axioms originalFramePairToNamed_reads_left
#print axioms originalFramePairToNamed_reads_right
#print axioms originalFramePairLanding_agrees

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFramePairLanding
