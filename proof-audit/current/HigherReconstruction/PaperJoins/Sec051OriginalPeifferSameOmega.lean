import HigherReconstruction.PaperJoins.Sec051OriginalPeifferWordOmega
import HigherReconstruction.PaperJoins.Sec051PeifferKernelSquares

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open PeifferLinear PeifferBridge FixedPhi ResidueDual Odd IsLocalRing
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsScalarTower K S M] [IsScalarTower K S R]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)
    {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D]
    [Algebra (O K) D] [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B)
    (Q : Parameter K B D) [IsLocalRing R] (l : CechSupport.Lift φ Q)
    (f : U.FourThree) (ar : U.AR φ Q)
    [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))
    {H : Matlis.Hull.Witness K R} (locDual : l.Stacks H)

/-- The only equivariance proofs used here are the two already verified
section-action equalities for this frame, mark and Stacks comparison. -/
def originalPeifferCoefficients (sec : (balanced (ordinaryData K R M)).Choice) :=
  coefficientsOfKernelSquares (ordinaryData K R M)
    (originalWordParameter (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q) sec
    (originalWordOmega (H:=H) U φ Q l f ar res locDual)
    (originalWordOmega_sigma_left (H:=H) U φ Q l f ar res locDual sec)
    (originalWordOmega_sigma_right (H:=H) U φ Q l f ar res locDual sec)

#check @originalPeifferCoefficients
#print axioms originalPeifferCoefficients
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
