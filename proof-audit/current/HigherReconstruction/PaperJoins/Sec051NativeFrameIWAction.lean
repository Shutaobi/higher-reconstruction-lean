import HigherReconstruction.PaperJoins.Sec051NativeFrameQuotientMaps

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.OriginalSyzygyQuotientPC
universe u

section NativeFrame
variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)

variable {K : Type u} [Field K] [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower K S R]
    {B : Type u} [Ring B] [Algebra K B] (φ : Stable R M ≃ₐ[K] B)
open ResidueDual Odd

theorem frameRead_pair_mk (a b : Module.End R M) (g : Module.End R (Fin n → R))
    (hg : U.cover.p.comp g = a.comp U.cover.p) (w : M →ₗ[R] LinearMap.ker U.cover.p) :
    frameRead U (actionStable R M U.cover.p U.cover.p a g hg b
      (sourceMk R M (LinearMap.ker U.cover.p) w)) =
      (U.stableActions ((U.even K).transport φ)).left (φ (Ideal.Quotient.mk (freeIdeal R M) a))
        ((U.stableActions ((U.even K).transport φ)).right
          (frameRead U (sourceMk R M (LinearMap.ker U.cover.p) w))
          (φ (Ideal.Quotient.mk (freeIdeal R M) b))) := by
  let w' : M →ₗ[R] U.syz := (syzKer U).symm.toLinearMap.comp w
  let r : Module.End R U.syz := frameOmega U a g hg
  let Y := U.stableActions ((U.even K).transport φ)
  let A := φ (Ideal.Quotient.mk (freeIdeal R M) a)
  let B' := φ (Ideal.Quotient.mk (freeIdeal R M) b)
  let z : M →ₗ[R] LinearMap.ker U.cover.p := ((omega R U.cover.p U.cover.p a g hg).comp w).comp b
  have hi : (syzKer U).symm.toLinearMap.comp z = r.comp (w'.comp b) :=
    LinearMap.ext (fun x => (frameOmega_conjugate U a g hg (w (b x))).symm)
  have h0 := frameRead_mk U w
  have h0' : frameRead U (sourceMk R M (LinearMap.ker U.cover.p) w) = descend w' :=
    h0.trans (underlyingMk_descend R M U.syz w')
  calc
    _ = frameRead U (sourceMk R M (LinearMap.ker U.cover.p) z) :=
      congrArg (frameRead U) (actionOnSourceMk R M U.cover.p a g hg b w)
    _ = underlyingMk R M U.syz ((syzKer U).symm.toLinearMap.comp z) := frameRead_mk U z
    _ = underlyingMk R M U.syz (r.comp (w'.comp b)) := congrArg (underlyingMk R M U.syz) hi
    _ = descend (r.comp (w'.comp b)) := underlyingMk_descend R M U.syz _
    _ = Y.left A (descend (w'.comp b)) :=
      (U.stable_left φ a (w'.comp b) g r hg (frameOmega_square U a g hg)).symm
    _ = Y.left A (Y.right (descend w') B') := congrArg (Y.left A) (U.stable_right φ w' b).symm
    _ = _ := congrArg (fun t : StableHom R M U.syz => Y.left A (Y.right t B')) h0'.symm

theorem frameRead_pair (a b : Module.End R M) (g : Module.End R (Fin n → R))
    (hg : U.cover.p.comp g = a.comp U.cover.p) (z : kernelStableModel R M (LinearMap.ker U.cover.p)) :
    frameRead U (actionStable R M U.cover.p U.cover.p a g hg b z) =
      (U.stableActions ((U.even K).transport φ)).left (φ (Ideal.Quotient.mk (freeIdeal R M) a))
        ((U.stableActions ((U.even K).transport φ)).right (frameRead U z)
          (φ (Ideal.Quotient.mk (freeIdeal R M) b))) :=
  sourceInduction R M (LinearMap.ker U.cover.p)
    (P:=fun t => frameRead U (actionStable R M U.cover.p U.cover.p a g hg b t) =
      (U.stableActions ((U.even K).transport φ)).left (φ (Ideal.Quotient.mk (freeIdeal R M) a))
        ((U.stableActions ((U.even K).transport φ)).right (frameRead U t)
          (φ (Ideal.Quotient.mk (freeIdeal R M) b))))
    (frameRead_pair_mk U φ a b g hg) z

theorem readEval_pair (a b : Module.End R M) (z : LinearMap.ker (E R M M)) :
    readEval U (actionTensor R M a b z) =
      (U.stableActions ((U.even K).transport φ)).left (φ (Ideal.Quotient.mk (freeIdeal R M) a))
        ((U.stableActions ((U.even K).transport φ)).right (readEval U z)
          (φ (Ideal.Quotient.mk (freeIdeal R M) b))) := by
  obtain ⟨w,rfl⟩ := (stableEquiv R M (coverBasis R n) U.cover.p U.cover.onto).surjective z
  rw [← stableEquiv_natural R M (coverBasis R n) (coverBasis R n) U.cover.p U.cover.p
    U.cover.onto U.cover.onto a (coverLift U a) (coverLift_square U a) b w]
  simp only [readEval_stable]
  exact frameRead_pair U φ a b (coverLift U a) (coverLift_square U a) w

variable {D : Type u} [Ring D] [Algebra K D] [Algebra (O K) D] [IsScalarTower K (O K) D]
    (Q : Parameter K B D) [IsLocalRing R] (f : U.FourThree) (i : U.ThreeSeven φ Q)

def evaluatedIW : LinearMap.ker (E R M M) ≃ₗ[K] ExtTarget φ Q :=
  ((readEval U).restrictScalars K).trans (U.iwEquiv φ Q f i)

theorem evaluatedIW_pair (a b : Module.End R M) (z : LinearMap.ker (E R M M)) :
    letI := reducedScalars φ Q
    evaluatedIW U φ Q f i (actionTensor R M a b z) =
      ExtTwo.Free.inducedBy R D
        ((LinearMap.mulLeft R (Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) b)))).comp
          (LinearMap.mulRight R (Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) a)))))
        (evaluatedIW U φ Q f i z) := by
  letI := reducedScalars φ Q
  change U.iwEquiv φ Q f i (readEval U (actionTensor R M a b z)) = _
  rw [readEval_pair U φ a b z]
  exact U.iwEquiv_pair φ Q f i
    (φ (Ideal.Quotient.mk (freeIdeal R M) a))
    (φ (Ideal.Quotient.mk (freeIdeal R M) b)) (readEval U z)

#print axioms frameRead_pair
#print axioms readEval_pair
#print axioms evaluatedIW
#print axioms evaluatedIW_pair
end NativeFrame
end Fibre.Frame.FrameBridgePC
end HigherReconstruction.D5Contact.Formal.Geometry
end