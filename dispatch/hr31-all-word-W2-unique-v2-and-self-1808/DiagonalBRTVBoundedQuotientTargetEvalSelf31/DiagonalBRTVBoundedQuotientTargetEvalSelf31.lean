import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalDiff31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalUnique31

/-!
Concrete check on the original native word table itself. The target
generators are its actual zero-length and named epsilon words, not
symbols in a replacement algebra. The resulting strict evaluation is
literally the identity in all degrees and on arbitrary finite supports.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
set_option maxHeartbeats 850000
set_option maxRecDepth 4300

def nativeWordTargetSelfGen31 :
    WordTargetGen31 k K (nativeWordTable31 k K) (fun A => A) where
  onZero A B p := wordIn k K (A:=A) (B:=B) 0 p
  eps A hA := epsilonWord31 k K A hA

theorem nativeWordTargetSelf_zeroD31 :
    WordTargetZeroComm31 k K (nativeWordTargetSelfGen31 k K) := by
  intro A B p f
  exact nativeWordD_zeroWord31 k K p f

theorem nativeWordTargetSelf_id31 :
    WordTargetIdLaw31 k K (nativeWordTargetSelfGen31 k K) := by
  intro A
  rfl

theorem nativeWordTargetSelf_epsD31 :
    WordTargetEpsDiff31 k K (nativeWordTargetSelfGen31 k K) := by
  intro A hA
  exact nativeWordTable31_epsilon_d k K A hA

private theorem nativeWordTargetSelf_transport31 {A B : BoundedCoh R} {p q : ℤ} (e : p=q)
    (f : Homogeneous A B p) :
    zeroWord k K (regrade e f) = concatWordTransport31 k K e (zeroWord k K f) := by
  cases e
  exact congrArg (zeroWord k K) (regrade_refl_word f)

theorem nativeWordTargetSelf_mul31 :
    WordTargetZeroMul31 k K (nativeWordTargetSelfGen31 k K) := by
  intro A B C p q n e g f
  change zeroWord k K (regrade ((add_comm p q).trans e) (compose g f)) =
    nativeWordTableM31 k K e (zeroWord k K g) (zeroWord k K f)
  have he : concatWord31 k K p q (zeroWord k K g) (zeroWord k K f) =
      zeroWord k K (compose g f) := by
    change concatWord31 k K p q (wordIn k K 0 q (ULift.up g)) (wordIn k K 0 p (ULift.up f)) =
      wordIn k K 0 (p+q) (ULift.up (compose g f))
    exact (concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q 0 0 (ULift.up g) (ULift.up f)).trans
      ((congrArg (wordIn k K (A:=A) (B:=C) 0 (p+q))
        (concatBlock31_zero k K (A:=A) (B:=B) (C:=C) p q 0 g (ULift.up f))).trans rfl)
  rw [nativeWordTableM31_apply, he]
  exact nativeWordTargetSelf_transport31 k K ((add_comm p q).trans e) (compose g f)

theorem nativeWordTargetSelf_eval31 (A B : BoundedCoh R) (p : ℤ) :
    wordTargetEval31 k K (nativeWordTargetSelfGen31 k K) A B p =
      (LinearMap.id : Word k K A B p →ₗ[k] Word k K A B p) := by
  have hz : ∀ (X Y : BoundedCoh R) (q : ℤ) (f : Homogeneous X Y q),
      (LinearMap.id : Word k K X Y q →ₗ[k] Word k K X Y q) (zeroWord k K f) =
        (nativeWordTargetSelfGen31 k K).onZero X Y q (ULift.up f) := by
    intro _ _ _ _
    rfl
  have he : ∀ (X : BoundedCoh R) (hX : K X),
      (LinearMap.id : Word k K X X (-1) →ₗ[k] Word k K X X (-1)) (epsilonWord31 k K X hX) =
        (nativeWordTargetSelfGen31 k K).eps X hX := by
    intro _ _
    rfl
  exact (wordTargetEval_unique31 k K (nativeWordTargetSelfGen31 k K)
    (fun _ _ _ => LinearMap.id) hz he (fun _ _ _ => rfl)
    (nativeWordTargetSelf_mul31 k K) (nativeWordTargetSelf_id31 k K) A B p).symm

#print axioms nativeWordTargetSelf_zeroD31
#print axioms nativeWordTargetSelf_id31
#print axioms nativeWordTargetSelf_epsD31
#print axioms nativeWordTargetSelf_mul31
#print axioms nativeWordTargetSelf_eval31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
