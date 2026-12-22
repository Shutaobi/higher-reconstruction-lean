import HigherReconstruction.PaperJoins.Sec051NativeFullOriginalIWCore

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open FiniteQuotient FiniteQuotient.Standard
open HigherReconstruction.ActualMixedDescentPC
universe u

section GenericMarks
variable {k L : Type u} [Field k] [Ring L] [Algebra k L] (V : HAdjoin.Data k L)

abbrev nativeMinus := HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full V) (-1)

/-- Take the inverse of the actual H⁰ marking only after the two ordinary
quotient labels have been fixed. -/
def atQuotientLabels (z : nativeMinus V) (x y : V.words.fragment.H0) : nativeMinus V :=
  cosLeft (HigherReconstruction.PeifferBar.Adjoined.full V) ((fullH0 V).symm x)
    (cosRight (HigherReconstruction.PeifferBar.Adjoined.full V) ((fullH0 V).symm y) z)

def sourceAct (a b : L) (z : nativeMinus V) : nativeMinus V :=
  atQuotientLabels V z (wordH0Quotient V a) (wordH0Quotient V b)

theorem sourceAct_real (a b : L) (z : nativeMinus V) :
    sourceAct V a b z =
      cosLeft (HigherReconstruction.PeifferBar.Adjoined.full V) (actualZeroMark V a)
        (cosRight (HigherReconstruction.PeifferBar.Adjoined.full V) (actualZeroMark V b) z) := rfl

theorem sourceAct_congr (a a' b b' : L) (z : nativeMinus V)
    (ha : wordH0Quotient V a = wordH0Quotient V a')
    (hb : wordH0Quotient V b = wordH0Quotient V b') :
    sourceAct V a b z = sourceAct V a' b' z := by
  have en : atQuotientLabels V z (wordH0Quotient V a) (wordH0Quotient V b) =
      atQuotientLabels V z (wordH0Quotient V a') (wordH0Quotient V b) :=
    congrArg (fun h : V.words.fragment.H0 => atQuotientLabels V z h (wordH0Quotient V b)) ha
  exact en.trans (congrArg (atQuotientLabels V z (wordH0Quotient V a')) hb)
end GenericMarks

section ActualMarks
variable (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

abbrev ordinaryData := (Standard.C R M).data K

private theorem quotientClip (x : Module.End R (R × M)) :
    wordH0Quotient (ordinaryData K R M) x =
      wordH0Quotient (ordinaryData K R M) (Standard.push (Standard.clip x)) :=
  (Standard.toA_clip (q:=wordH0Quotient (ordinaryData K R M))
    (h:=(ordinaryData K R M).words.quotientBy) x).symm.trans
    (Standard.toA_push (q:=wordH0Quotient (ordinaryData K R M))
      (h:=(ordinaryData K R M).words.quotientBy) (Standard.clip x))

theorem sourceAct_clip (a b : Module.End R (R × M)) (z : nativeMinus (ordinaryData K R M)) :
    sourceAct (ordinaryData K R M) a b z =
      sourceAct (ordinaryData K R M) (Standard.push (Standard.clip a)) (Standard.push (Standard.clip b)) z :=
  sourceAct_congr (ordinaryData K R M) a (Standard.push (Standard.clip a)) b
    (Standard.push (Standard.clip b)) z (quotientClip K R M a) (quotientClip K R M b)

#print axioms sourceAct_clip
end ActualMarks
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC

namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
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

theorem fullOriginalToIW_pair_allOriginalReps (a b : Module.End R (R × M))
    (z : nativeMinus (ordinaryData K R M)) :
    letI := reducedScalars φ Q
    fullOriginalToIW U φ Q f rd ar (sourceAct (ordinaryData K R M) a b z) =
      ExtTwo.Free.inducedBy R D
        ((LinearMap.mulLeft R (Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) (Standard.clip b))))).comp
          (LinearMap.mulRight R (Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) (Standard.clip a))))))
        (fullOriginalToIW U φ Q f rd ar z) := by
  letI := reducedScalars φ Q
  let G : nativeMinus (ordinaryData K R M) → ExtTarget φ Q := fun w => fullOriginalToIW U φ Q f rd ar w
  have h₁ := congrArg G (sourceAct_clip K R M a b z)
  have h₂ := congrArg G (sourceAct_real (ordinaryData K R M)
    (Standard.push (Standard.clip a)) (Standard.push (Standard.clip b)) z)
  have h₃ := fullOriginalToIW_pair U φ Q f rd ar (Standard.clip a) (Standard.clip b) z
  exact h₁.trans (h₂.trans h₃)

#print axioms fullOriginalToIW_pair_allOriginalReps
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
