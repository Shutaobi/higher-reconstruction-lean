import HigherReconstruction.PaperJoins.Sec051OriginalFullFrameBasisJoin
import HigherReconstruction.PaperJoins.Sec051NativeFullOriginalIWCore
import HigherReconstruction.PaperJoins.Sec051SameFrameNativeOmega

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalStableCoefficientPC
open ResidueDual Odd IsLocalRing

variable {K S R M : Type} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsScalarTower K S M] [IsScalarTower K S R]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)
    {B D : Type} [Ring B] [Algebra K B] [Ring D] [Algebra K D]
    [Algebra (O K) D] [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B)
    (Q : Parameter K B D) [IsLocalRing R] (l : CechSupport.Lift φ Q)
    (f : U.FourThree) (ar : U.AR φ Q)
    [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))
    {H : Matlis.Hull.Witness K R} (s : l.Stacks H)

set_option maxRecDepth 6500 in
/-- One cover, one ordinary mark, and one parameter lift. On each original
cohomology class the tensor/Ext route equals the geometric omega read of
the coordinate-basis stable class. No comparison isomorphism is a premise. -/
theorem originalFullStableToOmega
    (z : HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full
      ((FiniteQuotient.Standard.C R M).data K)) (-1)) :
    originalExtOmega U φ Q l f ar res s
      (fullOriginalToIW U φ Q f (originalReducedMark U φ Q l) ar z) =
    (originalStableDuality U φ Q l f ar res s).omega
      (frameRead U (originalFullStableCoefficient (R:=R) (M:=M) (k:=K) (I:=Fin n)
        U.cover.p U.cover.onto z)) := by
  let rd := originalReducedMark U φ Q l
  let du : LocalDuality φ Q res :=
    ((CechSupport.Lift.applyCitation (H:=H) (l:=l) s).completed res).localInput
  let read₀ : StableHom R M U.syz := readEval U (originalFullTensor K R M z)
  let stable₀ : StableHom R M U.syz := frameRead U
    (originalFullStableCoefficient (R:=R) (M:=M) (k:=K) (I:=Fin n) U.cover.p U.cover.onto z)
  have hs : stable₀ = read₀ := originalFullStable_frameRead U z
  have hfull := fullOriginalToIW_actual U φ Q f rd ar res du z
  have hmap := U.actual_map φ Q res f rd ar du read₀
  have hiw : fullOriginalToIW U φ Q f rd ar z = U.iwEquiv φ Q f (ar rd) stable₀ :=
    (hfull.symm.trans hmap).trans (congrArg (fun w : StableHom R M U.syz =>
      U.iwEquiv φ Q f (ar rd) w) hs.symm)
  exact (congrArg (fun v : ExtTarget φ Q => originalExtOmega U φ Q l f ar res s v) hiw).trans
    (originalExtOmega_iw U φ Q l f ar res s stable₀)

#print axioms originalFullStableToOmega
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
