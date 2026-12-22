import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroMergePositive31
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private theorem leftZeroMergeTransportUp31 {p q : ℤ} (e : p = q) (f : Homogeneous A C p) :
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) e (ULift.up f) =
      ULift.up (regrade e f) := by
  cases e
  exact congrArg ULift.up (regrade_refl_word f).symm

theorem leftZeroMerge31_zero_pure {q : ℤ} (g : Homogeneous B C q) (p : ℤ) (i : OneIdx K)
    (h : Homogeneous i.1.val B (p+1-i.2)) (f : Homogeneous A i.1.val i.2) :
    mergeN k K A 0 C (p+q) (postBlock31 k K (A:=A) g p 1
      (layerIn k K 0 p i (ULift.up h ⊗ₜ[k] ULift.up f))) =
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (leftZeroMergeDegree31 p q)
      (postBlock31 k K (A:=A) g (p+1) 0 (mergeN k K A 0 B p
        (layerIn k K 0 p i (ULift.up h ⊗ₜ[k] ULift.up f)))) := by
  rw [postBlock31_pure k K (A:=A) g p 0 i h (ULift.up f)]
  have e : (p+1-i.2)+q = (p+q)+1-i.2 := by omega
  change mergeN k K A 0 C (p+q) (onePure k K (p+q) i (regrade e (compose g h)) f) =
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (leftZeroMergeDegree31 p q)
      (postBlock31 k K (A:=A) g (p+1) 0 (mergeN k K A 0 B p (onePure k K p i h f)))
  rw [mergeN_zero k K (A:=A) (B:=C), mergeN_zero k K (A:=A) (B:=B)]
  rw [mergeOne_pure k K (A:=A) (B:=C), mergeOne_pure k K (A:=A) (B:=B)]
  simp only [postBlock31_zero_pure, leftZeroMergeTransportUp31, comp_smul_right,
    regrade_smul_word, compose_regrade_outer_word, compose_regrade_inner_word, concatHomTransport31_trans]
  rw [compose_assoc g h f]
  simp only [concatHomTransport31_trans]
  let w := regrade (show i.2+((p+1-i.2)+q) = (p+q)+1 by omega) (compose (compose g h) f)
  change (ULift.up (algebraMap k R (degreeSign k ((p+q)+1-i.2)) • w) : block k K A 0 C ((p+q)+1)) =
    ULift.up (algebraMap k R (degreeSign k q) • (algebraMap k R (degreeSign k (p+1-i.2)) • w))
  rw [leftZeroMergeHeadSign31 k p q i.2, map_mul, smul_smul]

theorem leftZeroMerge31_zero {q : ℤ} (g : Homogeneous B C q) (p : ℤ)
    (y : (block k K A 1 B p : Type (u+1))) :
    mergeN k K A 0 C (p+q) (postBlock31 k K (A:=A) g p 1 y) =
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (leftZeroMergeDegree31 p q)
        (postBlock31 k K (A:=A) g (p+1) 0 (mergeN k K A 0 B p y)) := by
  classical
  let L := (mergeN k K A 0 C (p+q)).comp (postBlock31 k K (A:=A) g p 1)
  let L' := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (leftZeroMergeDegree31 p q)).comp
    ((postBlock31 k K (A:=A) g (p+1) 0).comp (mergeN k K A 0 B p))
  have eq : L = degreeSign k q • L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
        (block k K A 0 i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro h f
    cases h with
    | up h =>
      cases f with
      | up f => exact leftZeroMerge31_zero_pure k K g p i h f
  exact LinearMap.congr_fun eq y

theorem leftZeroMerge31 {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (y : (block k K A (n+1) B p : Type (u+1))) :
    mergeN k K A n C (p+q) (postBlock31 k K (A:=A) g p (n+1) y) =
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (leftZeroMergeDegree31 p q)
        (postBlock31 k K (A:=A) g (p+1) n (mergeN k K A n B p y)) := by
  cases n with
  | zero => exact leftZeroMerge31_zero k K g p y
  | succ n => exact leftZeroMerge31_positive k K g n p y

#print axioms leftZeroMerge31_zero_pure
#print axioms leftZeroMerge31_zero
#print axioms leftZeroMerge31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
