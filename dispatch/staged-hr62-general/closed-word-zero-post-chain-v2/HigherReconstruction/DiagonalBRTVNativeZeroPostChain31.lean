import HigherReconstruction.DiagonalBRTVNativeZeroPostBlockHeadPrimitive31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatInternalLeibnizAll31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeWordRules31

/-! Postcomposition by the same closed native degree-zero arrow is a
chain map both in the individual internal length and on the total word
complex. The equality on wordIn retains the *exact* old block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private theorem nativeInternal_cast31 (n : ℕ) {p q : ℤ} (e : p=q)
    (z : (block k K A n B p : Type (u+1))) :
    internalN k K A n B q (concatBlockTransport31 k K (rfl : n=n) e z) =
      concatBlockTransport31 k K (rfl : n=n) (congrArg (fun t : ℤ => t+1) e)
        (internalN k K A n B p z) := by
  cases e
  rfl

private theorem nativeBlockDegree_cast_trans31 (n : ℕ) {p q r : ℤ} (e : p=q) (f : q=r)
    (z : (block k K A n B p : Type (u+1))) :
    concatBlockTransport31 k K (rfl : n=n) f (concatBlockTransport31 k K (rfl : n=n) e z) =
      concatBlockTransport31 k K (rfl : n=n) (e.trans f) z := by
  cases e
  cases f
  rfl

theorem nativeZeroPostBlock_internal31 (s : Homogeneous B C 0) (hs : delta 0 s = 0)
    (n : ℕ) (p : ℤ) (z : (block k K A n B p : Type (u+1))) :
    internalN k K A n C p (nativeZeroPostBlock31 k K s n p z) =
      nativeZeroPostBlock31 k K s n (p+1) (internalN k K A n B p z) := by
  have h := concatInternalLeibniz31 k K (A:=A) (B:=B) (C:=C) n (0:ℕ) p (0:ℤ) (ULift.up s) z
  have h₀ : internalN k K B 0 C 0 (ULift.up s) = 0 :=
    congrArg ULift.up hs
  rw [h₀,map_zero,LinearMap.zero_apply,map_zero,zero_add,show degreeSign k (0:ℤ)=1 from rfl,
    one_smul,concatBlock31_zero,concatBlock31_zero] at h
  change internalN k K A n C p
      (concatBlockTransport31 k K (rfl : n=n) (add_zero p) (postBlock31 k K (A:=A) s p n z)) =
    concatBlockTransport31 k K (rfl : n=n) (add_zero (p+1))
      (postBlock31 k K (A:=A) s (p+1) n (internalN k K A n B p z))
  rw [nativeInternal_cast31]
  refine (congrArg (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n)
    (congrArg (fun t : ℤ => t+1) (add_zero p))) h).trans ?_
  exact nativeBlockDegree_cast_trans31 k K (A:=A) (B:=C) n _ _ _

def nativeZeroPostWord31 (s : Homogeneous B C 0) (p : ℤ) :
    Word k K A B p →ₗ[k] Word k K A C p :=
  (concatWordTransport31 k K (add_zero p)).comp (concatWord31 k K p 0 (zeroWord k K s))

private theorem nativeZeroPostWord_transport_in31 {p q : ℤ} (e : p=q) (n : ℕ)
    (z : (block k K A n B p : Type (u+1))) :
    concatWordTransport31 k K e (wordIn k K n p z) =
      wordIn k K n q (concatBlockTransport31 k K (rfl : n=n) e z) := by
  cases e
  rfl

theorem nativeZeroPostWord_in31 (s : Homogeneous B C 0) (n : ℕ) (p : ℤ)
    (z : (block k K A n B p : Type (u+1))) :
    nativeZeroPostWord31 k K s p (wordIn k K n p z) =
      wordIn k K n p (nativeZeroPostBlock31 k K s n p z) := by
  change concatWordTransport31 k K (add_zero p)
      (concatWord31 k K p 0 (wordIn k K 0 0 (ULift.up s)) (wordIn k K n p z)) = _
  rw [concatWord31_wordIn_wordIn,concatBlock31_zero,nativeZeroPostWord_transport_in31]
  rfl

theorem nativeZeroPostWord_d31 (s : Homogeneous B C 0) (hs : delta 0 s = 0)
    (p : ℤ) (z : Word k K A B p) :
    wordD31 k K p (nativeZeroPostWord31 k K s p z) =
      nativeZeroPostWord31 k K s (p+1) (wordD31 k K p z) := by
  change wordD31 k K p (coneWordComp31 k K (add_zero p) (zeroWord k K s) z) = _
  have h₀ : zeroWord k K (0 : Homogeneous B C (0+1)) = 0 := by
    change wordIn k K (A:=B) (B:=C) 0 (0+1) 0 = 0
    rw [map_zero]
  rw [coneWordComp31_d,zeroWord31_d,hs,h₀,coneWordComp31_zero_left,zero_add,
    show degreeSign k (0:ℤ)=1 from rfl,one_smul]
  rfl

#print axioms nativeZeroPostBlock_internal31
#print axioms nativeZeroPostWord_in31
#print axioms nativeZeroPostWord_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
