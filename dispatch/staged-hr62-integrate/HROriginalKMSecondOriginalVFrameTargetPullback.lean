import HROriginalKMSecondOriginalVFrameTargetOverlap
import HROriginalKMSecondOriginalVFrameIntoAtlas

/-!
The inverse image of each named v-pivot in any original standard
frame is precisely the required chart open, not merely an open
subset landing there.  The proof uses the actual both-sided native
square and the genuine finite cover of the frame.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameTargetPullback

open W4Universal UniversalResidual
open HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalSecondOriginalVFrameLanding HROriginalSecondOriginalVFramePairLanding
open HROriginalSecondOriginalVFrameIntoAtlas HROriginalSecondOriginalVFrameTargetOverlap
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

attribute [local instance] originalVFramePatch_open vOriginalIncl_open

private theorem pullback_range {A B V W : Scheme.{u}} (p : A ⟶ V) (w : B ⟶ V)
    [IsOpenImmersion w] (a : W ⟶ A) (b : W ⟶ B) (h : IsPullback a b p w) :
    Set.range a.base = p.base ⁻¹' Set.range w.base := by
  let e := h.isoPullback
  have h₁ : e.hom ≫ pullback.fst p w = a := h.isoPullback_hom_fst
  have h₂ : e.inv ≫ a = pullback.fst p w := by rw [← h₁, e.inv_hom_id_assoc]
  calc
    Set.range a.base = Set.range (pullback.fst p w).base := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨e.hom.base z, ?_⟩
        rwa [← Scheme.comp_base_apply, h₁]
      · rintro ⟨z, hz⟩
        refine ⟨e.inv.base z, ?_⟩
        rwa [← Scheme.comp_base_apply, h₂]
    _ = _ := by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      rfl

theorem framePatchPastes_to_namedChart (i j : Fin 5) :
    IsPullback
      (originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i)
        (originalVArbitraryTripleSlots frame i j) Finset.subset_union_left)
      (originalFrameSlotMap K frame (actualOriginalVChangingSlots frame j)
        (originalVArbitraryTripleSlots frame i j) Finset.subset_union_right ≫ originalVFramePatchToPivot K frame j)
      (originalVFramePatchIncl K frame i ≫ originalVFrameIntoAtlas K frame) (vOriginalIncl K j) := by
  have h := (originalFramePair_toPivot_pullback K frame i j).paste_vert (vOriginalPairPullback K i j)
  rw [originalVFrameIntoAtlas_on_patch]
  rw [originalFramePairToNamed_reads_right] at h
  exact h

theorem framePatch_range_preimage_of_named (i : Fin 5) :
    Set.range (originalVFramePatchIncl K frame i).base =
      (originalVFrameIntoAtlas K frame).base ⁻¹' Set.range (vOriginalIncl K i).base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(originalVFramePatchToPivot K frame i).base y, ?_⟩
    change (vOriginalIncl K i).base ((originalVFramePatchToPivot K frame i).base y) =
      (originalVFrameIntoAtlas K frame).base ((originalVFramePatchIncl K frame i).base y)
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, originalVFrameIntoAtlas_on_patch]
    rfl
  · intro hx
    obtain ⟨j, y, hy⟩ := originalVFramePatch_covers K frame x
    let J := originalVArbitraryTripleSlots frame j i
    let a := originalFrameSlotMap K frame (actualOriginalVChangingSlots frame j) J Finset.subset_union_left
    let b := originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i) J Finset.subset_union_right
    have hr := pullback_range _ _ _ _ (framePatchPastes_to_namedChart K frame j i)
    have hyR : y ∈ Set.range a.base := by
      change y ∈ Set.range
        (originalFrameSlotMap K frame (actualOriginalVChangingSlots frame j) J Finset.subset_union_left).base
      rw [hr]
      change ((originalVFramePatchIncl K frame j ≫ originalVFrameIntoAtlas K frame).base) y ∈
        Set.range (vOriginalIncl K i).base
      rw [Scheme.comp_base_apply, hy]
      exact hx
    obtain ⟨z, hz⟩ := hyR
    have hSame := (originalFramePatch_pair_pullback K frame j i).w
    refine ⟨b.base z, ?_⟩
    calc
      (originalVFramePatchIncl K frame i).base (b.base z) =
          (originalVFramePatchIncl K frame j).base (a.base z) := by
        rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply]
        exact congrArg (fun f : originalFramePairOpen K frame j i ⟶ originalVFrameScheme K frame => f.base z)
          hSame.symm
      _ = x := (congrArg (fun t : originalVFramePatch K frame j =>
          (originalVFramePatchIncl K frame j).base t) hz).trans hy

theorem framePatch_actual_pullback_of_named (i : Fin 5) :
    IsPullback (originalVFramePatchIncl K frame i) (originalVFramePatchToPivot K frame i)
      (originalVFrameIntoAtlas K frame) (vOriginalIncl K i) := by
  let p := originalVFrameIntoAtlas K frame
  let g := vOriginalIncl K i
  let e := IsOpenImmersion.isoOfRangeEq (originalVFramePatchIncl K frame i) (pullback.fst p g) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact framePatch_range_preimage_of_named K frame i)
  have h₁ : e.hom ≫ pullback.fst p g = originalVFramePatchIncl K frame i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hComm : originalVFramePatchIncl K frame i ≫ p = originalVFramePatchToPivot K frame i ≫ g :=
    originalVFrameIntoAtlas_on_patch K frame i
  have h₂ : e.hom ≫ pullback.snd p g = originalVFramePatchToPivot K frame i := by
    rw [← cancel_mono g, Category.assoc, ← pullback.condition, ← Category.assoc, h₁, hComm]
  exact IsPullback.of_iso_pullback ⟨hComm⟩ e h₁ h₂

#print axioms framePatchPastes_to_namedChart
#print axioms framePatch_range_preimage_of_named
#print axioms framePatch_actual_pullback_of_named

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameTargetPullback
