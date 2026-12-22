import HROriginalKMSecondOriginalVFrameCover
import HROriginalKMSecondVAtlasGlue

/-!
The actual local arrows from one arbitrary original v-frame into the
genuine named-pivot v scheme, on its true five-open cover. Their old-v
arrow is literally its original coefficient projection. The separate
arbitrary-frame triple comparison supplies their compatibility.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding

open W4Universal UniversalResidual HROriginalSecondPivotSpec
open HROriginalSecondOriginalVFrameCover HROriginalSecondVAtlasGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

def originalVFrameFromOld : OldVChart K →+* ActualOriginalVFrameCut K frame :=
  (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))).comp MvPolynomial.C

def originalVFrameToOld : originalVFrameScheme K frame ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom (originalVFrameFromOld K frame))

theorem originalVFramePatchToPivot_overOld (i : Fin 5) :
    originalVFramePatchToPivot K frame i ≫ pivotToV K i =
      originalVFramePatchIncl K frame i ≫ originalVFrameToOld K frame := by
  let e := actualOriginalVFramePivotTransition K frame i
  let J := actualOriginalVChangingSlots frame i
  have h : e.symm.toRingHom.comp ((openSwitchedPivot K i J).comp (oldToResidual K i)) =
      (actualOriginalVFramePivotOpenRead K frame i).comp (originalVFrameFromOld K frame) := by
    apply RingHom.ext
    intro a
    apply e.injective
    change e (e.symm (openSwitchedPivot K i J (oldToResidual K i a))) =
      e (actualOriginalVFramePivotOpenRead K frame i (originalVFrameFromOld K frame a))
    rw [RingEquiv.apply_symm_apply]
    exact (actualOriginalVFramePivotTransition_old K frame i a).symm
  have hInv : (actualOriginalVFramePivotTransition K frame i).toCommRingCatIso.inv =
      CommRingCat.ofHom (actualOriginalVFramePivotTransition K frame i).symm.toRingHom := rfl
  simp only [originalVFramePatchToPivot, originalVFramePatchIsoPivot, originalVFramePatchIncl,
    originalVFrameToOld, pivotToV, ← Spec.map_comp, hInv, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

def originalVFramePatchLanding (i : Fin 5) :
    originalVFramePatch K frame i ⟶ vOriginalGlued K :=
  originalVFramePatchToPivot K frame i ≫ vOriginalIncl K i

theorem originalVFramePatchLanding_open (i : Fin 5) :
    IsOpenImmersion (originalVFramePatchLanding K frame i) := by
  letI := originalVFramePatchToPivot_open K frame i
  letI := vOriginalIncl_open K i
  unfold originalVFramePatchLanding
  infer_instance

theorem originalVFramePatchLanding_reads_old (i : Fin 5) :
    originalVFramePatchLanding K frame i ≫ vOriginalToOld K =
      originalVFramePatchIncl K frame i ≫ originalVFrameToOld K frame := by
  rw [originalVFramePatchLanding, Category.assoc, vOriginalToOld_reads, originalVFramePatchToPivot_overOld]

#print axioms originalVFramePatchToPivot_overOld
#print axioms originalVFramePatchLanding_open
#print axioms originalVFramePatchLanding_reads_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
