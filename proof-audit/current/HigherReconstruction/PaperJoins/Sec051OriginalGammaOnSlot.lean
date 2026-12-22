import HigherReconstruction.PaperJoins.Sec051OriginalPeifferSameOmega
import HigherReconstruction.PaperJoins.Sec051PeifferReadAtKernel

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

/-- The original positive γ evaluated at its marked geometric denominator. -/
theorem originalGamma_on_slot (sec t : (balanced (ordinaryData K R M)).Choice)
    (a b c : (Standard.C R M).A K) (j : ℕ) (x : Stable R M) :
    letI := reducedScalars φ Q
    let w := originalGammaKernel (ordinaryData K R M) sec t a b c
    let v := nativeKernelIW U φ Q f (originalReducedMark U φ Q l) ar w
    Omega.unwrap (((originalPeifferCoefficients (H:=H) U φ Q l f ar res locDual sec).cycle t).val a b c)
        ((supportChart φ Q res).cech (Parameter.slot (k:=K) j (Q.q (φ x)))) =
      H.seed.ell ((CechSupport.Lift.applyCitation (H:=H) (l:=l) locDual).duality
        (AdicCompletion.of (maximalIdeal R) (ExtTarget φ Q) v)
        (CechSupport.Loc.layer l.t D j (Q.q (φ x)))) := by
  letI := reducedScalars φ Q
  let P : Parameter K ((Standard.C R M).A K) D :=
    originalWordParameter (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q
  let e := originalWordOmega (H:=H) U φ Q l f ar res locDual
  let read : Omega K D → K := fun y =>
    Omega.unwrap y ((supportChart φ Q res).cech (Parameter.slot (k:=K) j (Q.q (φ x))))
  let out : LinearMap.ker (balanced (ordinaryData K R M)).bd → K := fun w =>
    H.seed.ell ((CechSupport.Lift.applyCitation (H:=H) (l:=l) locDual).duality
      (AdicCompletion.of (maximalIdeal R) (ExtTarget φ Q)
        (nativeKernelIW U φ Q f (originalReducedMark U φ Q l) ar w))
      (CechSupport.Loc.layer l.t D j (Q.q (φ x))))
  have each (w : LinearMap.ker (balanced (ordinaryData K R M)).bd) : read (e w) = out w :=
    originalExtOmega_fraction (H:=H) U φ Q l f ar res locDual
      (nativeKernelIW U φ Q f (originalReducedMark U φ Q l) ar w) j (Q.q (φ x))
  exact readGammaOfKernelSquares (k:=K) (D:=D) (ordinaryData K R M) P sec e
    (originalWordOmega_sigma_left (H:=H) U φ Q l f ar res locDual sec)
    (originalWordOmega_sigma_right (H:=H) U φ Q l f ar res locDual sec)
    t a b c read out each

#print axioms originalGamma_on_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
