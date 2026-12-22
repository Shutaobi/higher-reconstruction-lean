import HigherReconstruction.PaperJoins.Sec051NativeFullOriginalIWAllReps

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open OriginalFullMixedPC
universe u
variable {K L : Type u} [Field K] [Ring L] [Algebra K L] (V : HAdjoin.Data K L)

theorem actualKernelL_one (z : LinearMap.ker (balanced V).bd) : kernelL V 1 z = z :=
  Subtype.ext ((balanced V).leftOne z.val)

theorem actualKernelR_one (z : LinearMap.ker (balanced V).bd) : kernelR V 1 z = z :=
  Subtype.ext ((balanced V).rightOne z.val)

/-- Assemble the two existing word reads before any frame, scalar model,
or Ext quotient is instantiated. The actual caller supplies its checked
all-representatives equality, not a fresh geometric hypothesis. -/
theorem toKernelPair {T : Type u} (G : nativeMinus V → T) (act : T → T)
    (a b : L) (z : LinearMap.ker (balanced V).bd)
    (h : G (sourceAct V a b (fullHminus V z)) = act (G (fullHminus V z))) :
    G (fullHminus V (kernelL V a (kernelR V b z))) = act (G (fullHminus V z)) := by
  have h₀ : sourceAct V a b (fullHminus V z) =
      fullHminus V (kernelL V a (kernelR V b z)) :=
    (sourceAct_real V a b (fullHminus V z)).trans (originalMarks_both V a b z)
  exact (congrArg G h₀.symm).trans h

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC

namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open ResidueDual Odd
universe u

private theorem mulLeftOne_comp_right {R D : Type u} [CommRing R] [Ring D] [Algebra R D]
    (c a : D) (hc : c = 1) :
    (LinearMap.mulLeft R c).comp (LinearMap.mulRight R a) = LinearMap.mulRight R a := by
  apply LinearMap.ext
  intro x
  change c * (x * a) = x * a
  rw [hc, one_mul]

private theorem mulLeft_comp_rightOne {R D : Type u} [CommRing R] [Ring D] [Algebra R D]
    (b c : D) (hc : c = 1) :
    (LinearMap.mulLeft R b).comp (LinearMap.mulRight R c) = LinearMap.mulLeft R b := by
  apply LinearMap.ext
  intro x
  change b * (x * c) = b * x
  rw [hc, mul_one]

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsScalarTower K S M] [IsScalarTower K S R]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)
    {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D]
    [Algebra (O K) D] [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B)
    (Q : Parameter K B D) [IsLocalRing R]
    (f : U.FourThree) (rd : U.ReducedDual φ Q) (ar : U.AR φ Q)

def originalLiftLabel (c : Module.End R (R × M)) : D :=
  Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) (Standard.clip c)))

omit [IsLocalRing R] in
theorem originalLiftLabel_one : originalLiftLabel φ Q 1 = 1 := by
  have hclip : Standard.clip (1 : Module.End R (R × M)) = 1 := by
    ext x
    rfl
  simp only [originalLiftLabel, hclip, map_one]

def nativeKernelIW : LinearMap.ker (balanced (ordinaryData K R M)).bd ≃ₗ[K] ExtTarget φ Q :=
  (fullHminus (ordinaryData K R M)).trans (fullOriginalToIW U φ Q f rd ar)

set_option maxRecDepth 6500 in
theorem nativeKernelIW_apply (z : LinearMap.ker (balanced (ordinaryData K R M)).bd) :
    nativeKernelIW U φ Q f rd ar z = fullOriginalToIW U φ Q f rd ar (fullHminus (ordinaryData K R M) z) := rfl

set_option maxRecDepth 6500 in
theorem nativeKernelIW_pair (a b : Module.End R (R × M))
    (z : LinearMap.ker (balanced (ordinaryData K R M)).bd) :
    letI := reducedScalars φ Q
    nativeKernelIW U φ Q f rd ar
      (kernelL (ordinaryData K R M) a (kernelR (ordinaryData K R M) b z)) =
      ExtTwo.Free.inducedBy R D
        ((LinearMap.mulLeft R (originalLiftLabel φ Q b)).comp
          (LinearMap.mulRight R (originalLiftLabel φ Q a)))
        (nativeKernelIW U φ Q f rd ar z) := by
  letI := reducedScalars φ Q
  let V : HAdjoin.Data K (Module.End R (R × M)) := ordinaryData K R M
  let G : nativeMinus V → ExtTarget φ Q := fun w => fullOriginalToIW U φ Q f rd ar w
  let A : ExtTarget φ Q → ExtTarget φ Q := fun v =>
    ExtTwo.Free.inducedBy R D ((LinearMap.mulLeft R (originalLiftLabel φ Q b)).comp
      (LinearMap.mulRight R (originalLiftLabel φ Q a))) v
  let m₀ : LinearMap.ker (balanced V).bd := kernelL V a (kernelR V b z)
  have hobs : G (sourceAct V a b (fullHminus V z)) = A (G (fullHminus V z)) :=
    fullOriginalToIW_pair_allOriginalReps U φ Q f rd ar a b (fullHminus V z)
  have hk : G (fullHminus V m₀) = A (G (fullHminus V z)) :=
    toKernelPair V G A a b z hobs
  have hs : nativeKernelIW U φ Q f rd ar m₀ = G (fullHminus V m₀) :=
    nativeKernelIW_apply U φ Q f rd ar m₀
  have ht : G (fullHminus V z) = nativeKernelIW U φ Q f rd ar z :=
    (nativeKernelIW_apply U φ Q f rd ar z).symm
  calc
    nativeKernelIW U φ Q f rd ar m₀ = G (fullHminus V m₀) := hs
    _ = A (G (fullHminus V z)) := hk
    _ = A (nativeKernelIW U φ Q f rd ar z) := congrArg A ht

set_option maxRecDepth 6500 in
theorem nativeKernelIW_left (a : Module.End R (R × M))
    (z : LinearMap.ker (balanced (ordinaryData K R M)).bd) :
    letI := reducedScalars φ Q
    nativeKernelIW U φ Q f rd ar (kernelL (ordinaryData K R M) a z) =
      ExtTwo.Free.inducedBy R D (LinearMap.mulRight R (originalLiftLabel φ Q a)) (nativeKernelIW U φ Q f rd ar z) := by
  letI := reducedScalars φ Q
  let V : HAdjoin.Data K (Module.End R (R × M)) := ordinaryData K R M
  let G : LinearMap.ker (balanced V).bd → ExtTarget φ Q := fun w => nativeKernelIW U φ Q f rd ar w
  let read : Module.End R D → ExtTarget φ Q := fun t => ExtTwo.Free.inducedBy R D t (G z)
  let L : Module.End R D := LinearMap.mulRight R (originalLiftLabel φ Q a)
  let J : Module.End R D := (LinearMap.mulLeft R (originalLiftLabel φ Q 1)).comp L
  have hs : G (kernelL V a z) = G (kernelL V a (kernelR V 1 z)) :=
    congrArg (fun w : LinearMap.ker (balanced V).bd => G (kernelL V a w)) (actualKernelR_one V z).symm
  have hp : G (kernelL V a (kernelR V 1 z)) = read J :=
    nativeKernelIW_pair U φ Q f rd ar a 1 z
  have ht : J = L := mulLeftOne_comp_right (R:=R) (D:=D) (originalLiftLabel φ Q 1)
    (originalLiftLabel φ Q a) (originalLiftLabel_one φ Q)
  calc
    G (kernelL V a z) = G (kernelL V a (kernelR V 1 z)) := hs
    _ = read J := hp
    _ = read L := congrArg read ht

set_option maxRecDepth 6500 in
theorem nativeKernelIW_right (b : Module.End R (R × M))
    (z : LinearMap.ker (balanced (ordinaryData K R M)).bd) :
    letI := reducedScalars φ Q
    nativeKernelIW U φ Q f rd ar (kernelR (ordinaryData K R M) b z) =
      ExtTwo.Free.inducedBy R D (LinearMap.mulLeft R (originalLiftLabel φ Q b)) (nativeKernelIW U φ Q f rd ar z) := by
  letI := reducedScalars φ Q
  let V : HAdjoin.Data K (Module.End R (R × M)) := ordinaryData K R M
  let G : LinearMap.ker (balanced V).bd → ExtTarget φ Q := fun w => nativeKernelIW U φ Q f rd ar w
  let read : Module.End R D → ExtTarget φ Q := fun t => ExtTwo.Free.inducedBy R D t (G z)
  let L : Module.End R D := LinearMap.mulLeft R (originalLiftLabel φ Q b)
  let J : Module.End R D := L.comp (LinearMap.mulRight R (originalLiftLabel φ Q 1))
  have hs : G (kernelR V b z) = G (kernelL V 1 (kernelR V b z)) :=
    congrArg G (actualKernelL_one V (kernelR V b z)).symm
  have hp : G (kernelL V 1 (kernelR V b z)) = read J :=
    nativeKernelIW_pair U φ Q f rd ar 1 b z
  have ht : J = L := mulLeft_comp_rightOne (R:=R) (D:=D) (originalLiftLabel φ Q b)
    (originalLiftLabel φ Q 1) (originalLiftLabel_one φ Q)
  calc
    G (kernelR V b z) = G (kernelL V 1 (kernelR V b z)) := hs
    _ = read J := hp
    _ = read L := congrArg read ht

#print axioms originalLiftLabel_one
#print axioms nativeKernelIW_left
#print axioms nativeKernelIW_right
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
