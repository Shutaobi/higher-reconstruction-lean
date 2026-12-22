import HigherReconstruction.DiagonalBRTVBoundedQuotientPostBlockZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeN
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeMergeCancellation

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem leftZeroMergeDegree31 (p q : ℤ) : (p+1)+q = (p+q)+1 := by omega

theorem leftZeroMergeHeadSign31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-r) = degreeSign k q * degreeSign k (p+1-r) :=
  (congrArg (degreeSign k) (show (p+q)+1-r = (p+1-r)+q by omega)).trans
    (degreeSign_add (R:=k) (p+1-r) q)

private theorem leftZeroMergeInnerSign31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-r-1) = degreeSign k q * degreeSign k (p+1-r-1) :=
  (congrArg (degreeSign k) (show (p+q)+1-r-1 = (p+1-r-1)+q by omega)).trans
    (degreeSign_add (R:=k) (p+1-r-1) q)

theorem leftZeroOuterMerge31_pure {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (i j : OneIdx K) (h : Homogeneous i.1.val B (p+1-i.2))
    (a : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) n (p+q) (postBlock31 k K (A:=A) g p (n+2)
      (layerIn k K (n+1) p i (ULift.up h ⊗ₜ[k] layerIn k K n i.2 j (ULift.up a ⊗ₜ[k] v)))) =
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)
      (postBlock31 k K (A:=A) g (p+1) (n+1) (outerMergeN k K (A:=A) (B:=B) n p
        (layerIn k K (n+1) p i (ULift.up h ⊗ₜ[k] layerIn k K n i.2 j (ULift.up a ⊗ₜ[k] v))))) := by
  rw [postBlock31_pure k K (A:=A) g p (n+1) i h]
  rw [outerMergeN_read k K (A:=A) (B:=C)]
  rw [outerMergeN_read k K (A:=A) (B:=B) n p i j h a v]
  simp only [map_smul, postBlock31_pure]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (leftZeroMergeDegree31 p q) (rfl : j.2=j.2) j.1]
  rw [leftZeroMergeHeadSign31 k p q i.2]
  simp only [compose_regrade_outer_word, compose_regrade_inner_word, concatHomTransport31_trans, smul_smul]
  rw [compose_assoc g h a]
  simp only [concatHomTransport31_trans]
  rfl

theorem leftZeroOuterMerge31 {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (z : (block k K A (n+2) B p : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) n (p+q) (postBlock31 k K (A:=A) g p (n+2) z) =
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)
        (postBlock31 k K (A:=A) g (p+1) (n+1) (outerMergeN k K (A:=A) (B:=B) n p z)) := by
  classical
  let L := (outerMergeN k K (A:=A) (B:=C) n (p+q)).comp (postBlock31 k K (A:=A) g p (n+2))
  let L' := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)).comp
    ((postBlock31 k K (A:=A) g (p+1) (n+1)).comp (outerMergeN k K (A:=A) (B:=B) n p))
  have eq : L = degreeSign k q • L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
        (block k K A (n+1) i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro h y
    let lift : (block k K A (n+1) i.1.val i.2 : Type (u+1)) →ₗ[k]
        (block k K A (n+2) B p : Type (u+1)) :=
      (layerIn k K (n+1) p i).comp (TensorProduct.mk k _ _ h)
    have eq' : L.comp lift = (degreeSign k q • L').comp lift := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : OneIdx K => (block k K j.1.val 0 i.1.val (i.2+1-j.2) : Type (u+1)) ⊗[k]
          (block k K A n j.1.val j.2 : Type (u+1)))
      intro j
      apply TensorProduct.ext'
      intro a v
      cases h with
      | up h =>
        cases a with
        | up a => exact leftZeroOuterMerge31_pure k K g n p i j h a v
    exact LinearMap.congr_fun eq' y
  exact LinearMap.congr_fun eq z

theorem leftZeroInnerMerge31_pure {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ) (i : OneIdx K)
    (h : Homogeneous i.1.val B (p+1-i.2)) (v : (block k K A (n+1) i.1.val i.2 : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q)
      (postBlock31 k K (A:=A) g p (n+2) (layerIn k K (n+1) p i (ULift.up h ⊗ₜ[k] v))) =
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)
      (postBlock31 k K (A:=A) g (p+1) (n+1)
        (innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) p
          (layerIn k K (n+1) p i (ULift.up h ⊗ₜ[k] v)))) := by
  rw [postBlock31_pure k K (A:=A) g p (n+1) i h v]
  rw [innerMergeSuccN_read k K (A:=A) (B:=C)]
  rw [innerMergeSuccN_read k K (A:=A) (B:=B) n (mergeN k K A n) p i h v]
  simp only [map_smul]
  rw [postBlock31_pure k K (A:=A) (B:=B) (C:=C) g (p+1) n (i.1,i.2+1)
    (regrade (show p+1-i.2 = (p+1)+1-(i.2+1) by omega) h) (mergeN k K A n i.1.val i.2 v)]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (leftZeroMergeDegree31 p q) (rfl : i.2+1=i.2+1) i.1]
  rw [leftZeroMergeInnerSign31 k p q i.2]
  first
  | simpa only [compose_regrade_inner_word, concatHomTransport31_trans, smul_smul]
  | simp only [compose_regrade_inner_word, concatHomTransport31_trans, smul_smul]
    rfl

theorem leftZeroInnerMerge31 {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (z : (block k K A (n+2) B p : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q) (postBlock31 k K (A:=A) g p (n+2) z) =
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)
        (postBlock31 k K (A:=A) g (p+1) (n+1)
          (innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) p z)) := by
  classical
  let L := (innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q)).comp
    (postBlock31 k K (A:=A) g p (n+2))
  let L' := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)).comp
    ((postBlock31 k K (A:=A) g (p+1) (n+1)).comp
      (innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) p))
  have eq : L = degreeSign k q • L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
        (block k K A (n+1) i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro x v
    cases x with
    | up h => exact leftZeroInnerMerge31_pure k K g n p i h v
  exact LinearMap.congr_fun eq z

theorem leftZeroMerge31_positive {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (z : (block k K A (n+2) B p : Type (u+1))) :
    mergeN k K A (n+1) C (p+q) (postBlock31 k K (A:=A) g p (n+2) z) =
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroMergeDegree31 p q)
        (postBlock31 k K (A:=A) g (p+1) (n+1) (mergeN k K A (n+1) B p z)) := by
  rw [mergeN_succ k K (A:=A) (B:=C), mergeN_succ k K (A:=A) (B:=B)]
  simp only [LinearMap.add_apply, map_add, smul_add]
  rw [leftZeroOuterMerge31 k K g n p z, leftZeroInnerMerge31 k K g n p z]

#print axioms leftZeroMergeDegree31
#print axioms leftZeroMergeHeadSign31
#print axioms leftZeroOuterMerge31_pure
#print axioms leftZeroOuterMerge31
#print axioms leftZeroInnerMerge31_pure
#print axioms leftZeroInnerMerge31
#print axioms leftZeroMerge31_positive
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
