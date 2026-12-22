import HigherReconstruction.PaperJoins.Sec051OriginalPeifferWordParameter
import HigherReconstruction.PaperJoins.Sec051SameFrameNativeOmega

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

def originalWordOmega :
    LinearMap.ker (balanced (ordinaryData K R M)).bd ≃ₗ[K] Omega K D :=
  (nativeKernelIW U φ Q f (originalReducedMark U φ Q l) ar).trans
    (originalExtOmega (H:=H) U φ Q l f ar res locDual)

theorem originalWordOmega_sigma_left (sec : (balanced (ordinaryData K R M)).Choice)
    (a : (Standard.C R M).A K)
    (z : LinearMap.ker (balanced (ordinaryData K R M)).bd) :
    originalWordOmega (H:=H) U φ Q l f ar res locDual (kernelL (ordinaryData K R M) (sec.σ a) z) =
      (originalWordParameter (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q).actions.left a (originalWordOmega (H:=H) U φ Q l f ar res locDual z) := by
  letI := reducedScalars φ Q
  let F₀ : LinearMap.ker (balanced (ordinaryData K R M)).bd → ExtTarget φ Q :=
    fun w => nativeKernelIW U φ Q f (originalReducedMark U φ Q l) ar w
  let E : ExtTarget φ Q → Omega K D := fun v => originalExtOmega (H:=H) U φ Q l f ar res locDual v
  let b : B := φ (Ideal.Quotient.mk (freeIdeal R M) (Standard.clip (sec.σ a)))
  have h₁ := congrArg E (nativeKernelIW_left U φ Q f (originalReducedMark U φ Q l) ar (sec.σ a) z)
  have h₂ := originalExtOmega_left (H:=H) U φ Q l f ar res locDual b (F₀ z)
  have h₃ := congrArg (fun v : D => Omega.left v (E (F₀ z))) (wordParameter_lift (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q sec a)
  exact h₁.trans (h₂.trans h₃)

theorem originalWordOmega_sigma_right (sec : (balanced (ordinaryData K R M)).Choice)
    (a : (Standard.C R M).A K)
    (z : LinearMap.ker (balanced (ordinaryData K R M)).bd) :
    originalWordOmega (H:=H) U φ Q l f ar res locDual (kernelR (ordinaryData K R M) (sec.σ a) z) =
      (originalWordParameter (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q).actions.right (originalWordOmega (H:=H) U φ Q l f ar res locDual z) a := by
  letI := reducedScalars φ Q
  let F₀ : LinearMap.ker (balanced (ordinaryData K R M)).bd → ExtTarget φ Q :=
    fun w => nativeKernelIW U φ Q f (originalReducedMark U φ Q l) ar w
  let E : ExtTarget φ Q → Omega K D := fun v => originalExtOmega (H:=H) U φ Q l f ar res locDual v
  let b : B := φ (Ideal.Quotient.mk (freeIdeal R M) (Standard.clip (sec.σ a)))
  have h₁ := congrArg E (nativeKernelIW_right U φ Q f (originalReducedMark U φ Q l) ar (sec.σ a) z)
  have h₂ := originalExtOmega_right (H:=H) U φ Q l f ar res locDual b (F₀ z)
  have h₃ := congrArg (fun v : D => Omega.right v (E (F₀ z))) (wordParameter_lift (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q sec a)
  exact h₁.trans (h₂.trans h₃)

#check @originalWordOmega
#check @originalWordOmega_sigma_left
#check @originalWordOmega_sigma_right
#print axioms originalWordOmega
#print axioms originalWordOmega_sigma_left
#print axioms originalWordOmega_sigma_right
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
