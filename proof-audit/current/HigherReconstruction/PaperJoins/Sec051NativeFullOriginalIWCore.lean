import HigherReconstruction.PaperJoins.Sec051NativeOriginalOuterFull
import HigherReconstruction.PaperJoins.Sec051NativeFrameIWAction

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined HigherReconstruction.ActualMixedDescentPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open HigherReconstruction.OriginalSyzygyQuotientPC
open ResidueDual Odd
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsScalarTower K S M] [IsScalarTower K S R]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)
    {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D]
    [Algebra (O K) D] [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B)
    (Q : Parameter K B D) [IsLocalRing R]
    (f : U.FourThree) (rd : U.ReducedDual φ Q) (ar : U.AR φ Q)

private abbrev WA (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M] :=
  (Standard.C R M).data K

/-- On the same original full DG algebra and the very same finite-free cover U. -/
def fullOriginalToIW :
    HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full (WA K R M)) (-1) ≃ₗ[K] ExtTarget φ Q :=
  (originalFullTensor K R M).trans (evaluatedIW U φ Q f (ar rd))

variable (res : Function.Surjective (algebraMap K (R ⧸ IsLocalRing.maximalIdeal R)))
  (du : LocalDuality φ Q res)

theorem fullOriginalToIW_actual (z : HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full (WA K R M)) (-1)) :
    (U.byCitations φ Q res f rd ar du).iw (readEval U (originalFullTensor K R M z)) =
      fullOriginalToIW U φ Q f rd ar z :=
  U.actual_map φ Q res f rd ar du _

/-- Raw degree-zero representatives are the canonical M-corner pushes.
The source acts on true full cohomology, not by an invented transport,
and the target acts by the contravariant induced map on the same Ext². -/
theorem fullOriginalToIW_pair (a b : Module.End R M)
    (z : HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full (WA K R M)) (-1)) :
    letI := reducedScalars φ Q
    fullOriginalToIW U φ Q f rd ar
      (cosLeft (HigherReconstruction.PeifferBar.Adjoined.full (WA K R M))
        (actualZeroMark (WA K R M) (Standard.push a))
        (cosRight (HigherReconstruction.PeifferBar.Adjoined.full (WA K R M))
          (actualZeroMark (WA K R M) (Standard.push b)) z)) =
      ExtTwo.Free.inducedBy R D
        ((LinearMap.mulLeft R (Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) b)))).comp
          (LinearMap.mulRight R (Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) a)))))
        (fullOriginalToIW U φ Q f rd ar z) := by
  letI := reducedScalars φ Q
  exact (congrArg (evaluatedIW U φ Q f (ar rd))
    (originalFullTensor_pair K R M a b z)).trans
    (evaluatedIW_pair U φ Q f (ar rd) a b (originalFullTensor K R M z))

#print axioms fullOriginalToIW_actual
#print axioms fullOriginalToIW_pair
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
