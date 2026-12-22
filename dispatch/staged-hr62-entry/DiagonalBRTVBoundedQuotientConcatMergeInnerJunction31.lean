import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeLawShape31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroMerge31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem concatMergeInnerShift31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-(p+r)-1) = degreeSign k (q+1-r-1) :=
  congrArg (degreeSign k) (by omega)

theorem concatMergeInnerPair31 (q r : ℤ) :
    degreeSign k (q+1-r-1) * degreeSign k r = degreeSign k q :=
  (degreeSign_add (R:=k) r (q+1-r-1)).symm.trans
    (congrArg (degreeSign k) (show r+(q+1-r-1) = q by omega))

private theorem concatMergeTailSMul31 (n : ℕ) (s : ℤ) (i : OneIdx K)
    (a : k) (g : Homogeneous i.1.val C (s+1-i.2))
    (w : (block k K A n i.1.val i.2 : Type (u+1))) :
    layerIn k K n s i (ULift.up g ⊗ₜ[k] (a • w)) =
      a • layerIn k K n s i (ULift.up g ⊗ₜ[k] w) := by
  let F : (block k K A n i.1.val i.2 : Type (u+1)) →ₗ[k] (block k K A (n+1) C s : Type (u+1)) :=
    (layerIn k K n s i).comp (TensorProduct.mk k _ _ (ULift.up g))
  exact map_smul F a w

theorem concatInnerJunction31_pure (n : ℕ) (p q r : ℤ) (X : {Y : BoundedCoh R // K Y})
    (g : Homogeneous X.val C (q+1-r)) (h : Homogeneous B X.val r)
    (x : (block k K A (n+1) B p : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q)
      (concatBlock31 k K A B 1 C (n+1) p q (layerIn k K 0 q (X,r) (ULift.up g ⊗ₜ[k] ULift.up h)) x) =
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeRightDegree31 p q)
      (concatBlock31 k K A B 1 C n (p+1) q (layerIn k K 0 q (X,r) (ULift.up g ⊗ₜ[k] ULift.up h))
        (mergeN k K A n B p x)) := by
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q (n+1) 0 (X,r) g (ULift.up h) x]
  rw [concatBlock31_zero k K (A:=A) (B:=B) (C:=X.val) p r (n+1) h x]
  rw [innerMergeSuccN_read k K (A:=A) (B:=C) n (mergeN k K A n) (p+q) (X,p+r)]
  rw [leftZeroMerge31 k K (A:=A) (B:=B) (C:=X.val) h n p x]
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) (p+1) q n 0 (X,r) g (ULift.up h)]
  rw [concatBlock31_zero k K (A:=A) (B:=B) (C:=X.val) (p+1) r n h]
  change _ = degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C)
    (rfl : n+1=n+1) (concatMergeRightDegree31 p q)
    (layerIn k K n ((p+1)+q) (X,(p+1)+r)
      (ULift.up (regrade (concatHeadDegree31 (p+1) q r) g) ⊗ₜ[k]
        postBlock31 k K (A:=A) h (p+1) n (mergeN k K A n B p x)))
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (concatMergeRightDegree31 p q) (concatMergeRightDegree31 p r) X]
  rw [concatMergeTailSMul31 k K (A:=A) (C:=C) n ((p+q)+1) (X,(p+r)+1)]
  rw [concatMergeInnerShift31 k p q r, smul_smul, concatMergeInnerPair31 k q r]
  first
  | simpa only [concatHomTransport31_trans]
  | simp only [concatHomTransport31_trans]
    rfl

theorem concatInnerJunction31 (n : ℕ) (p q : ℤ)
    (y : (block k K B 1 C q : Type (u+1))) (x : (block k K A (n+1) B p : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q) (concatBlock31 k K A B 1 C (n+1) p q y x) =
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeRightDegree31 p q)
        (concatBlock31 k K A B 1 C n (p+1) q y (mergeN k K A n B p x)) := by
  classical
  let F := (innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q)).comp
    ((concatBlock31 k K A B 1 C (n+1) p q).flip x)
  let G := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeRightDegree31 p q)).comp
    ((concatBlock31 k K A B 1 C n (p+1) q).flip (mergeN k K A n B p x))
  have eq : F = degreeSign k q • G := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B 0 i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro u w
    rcases i with ⟨X,r⟩
    cases u with
    | up g =>
      cases w with
      | up h => exact concatInnerJunction31_pure k K n p q r X g h x
  exact LinearMap.congr_fun eq y

#print axioms concatMergeInnerShift31
#print axioms concatMergeInnerPair31
#print axioms concatInnerJunction31_pure
#print axioms concatInnerJunction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
