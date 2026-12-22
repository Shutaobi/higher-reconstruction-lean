import HROriginalKMSecondOriginalVFrameCover
import HROriginalKMSecondPivotSpec

/-!
Original coefficient data for one arbitrary standard frame, isolated
from native Spec/iso elaboration.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding

open W4Universal UniversalResidual
open HROriginalSecondOriginalVFrameCover HROriginalSecondPivotSpec
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

def originalVFrameFromOld : OldVChart K →+* ActualOriginalVFrameCut K frame :=
  (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))).comp MvPolynomial.C

theorem originalVFramePatch_ring_coeff (i : Fin 5) :
    (actualOriginalVFramePivotTransition K frame i).symm.toRingHom.comp
        ((openSwitchedPivot K i (actualOriginalVChangingSlots frame i)).comp (oldToResidual K i)) =
      (actualOriginalVFramePivotOpenRead K frame i).comp (originalVFrameFromOld K frame) := by
  let e := actualOriginalVFramePivotTransition K frame i
  let J := actualOriginalVChangingSlots frame i
  apply RingHom.ext
  intro a
  apply e.injective
  change e (e.symm (openSwitchedPivot K i J (oldToResidual K i a))) =
    e (actualOriginalVFramePivotOpenRead K frame i (originalVFrameFromOld K frame a))
  rw [RingEquiv.apply_symm_apply]
  exact (actualOriginalVFramePivotTransition_old K frame i a).symm

#print axioms originalVFramePatch_ring_coeff

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
