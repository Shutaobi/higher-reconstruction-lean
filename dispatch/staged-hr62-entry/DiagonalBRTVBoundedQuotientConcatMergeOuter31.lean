import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31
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

theorem concatMergeLeftDegree31 (p q : ℤ) : p+(q+1) = (p+q)+1 := by omega
theorem concatMergeRightDegree31 (p q : ℤ) : (p+1)+q = (p+q)+1 := by omega
theorem concatMergeLength31 (n m : ℕ) : n+(m+1) = (n+1)+m := by omega

def ConcatMergeLeibniz31 (A B C : BoundedCoh R) (n m : ℕ) (p q : ℤ) : Prop :=
  ∀ (y : (block k K B (m+1) C q : Type (u+1))) (x : (block k K A (n+1) B p : Type (u+1))),
    mergeN k K A ((n+1)+m) C (p+q) (concatBlock31 k K A B (m+1) C (n+1) p q y x) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+1)+m=(n+1)+m) (concatMergeLeftDegree31 p q)
        (concatBlock31 k K A B m C (n+1) p (q+1) (mergeN k K B m C q y) x) +
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (concatMergeLength31 n m) (concatMergeRightDegree31 p q)
        (concatBlock31 k K A B (m+1) C n (p+1) q y (mergeN k K A n B p x))

theorem concatMergeHeadShift31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-(p+r)) = degreeSign k (q+1-r) :=
  congrArg (degreeSign k) (by omega)

theorem concatOuterMerge31_pure (n m : ℕ) (p q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val C (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K B m j.1.val j.2 : Type (u+1))) (x : (block k K A n B p : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) (n+m) (p+q)
      (concatBlock31 k K A B (m+2) C n p q
        (layerIn k K (m+1) q i (ULift.up g ⊗ₜ[k] layerIn k K m i.2 j (ULift.up h ⊗ₜ[k] v))) x) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatMergeLeftDegree31 p q)
      (concatBlock31 k K A B (m+1) C n p (q+1)
        (outerMergeN k K (A:=B) (B:=C) m q
          (layerIn k K (m+1) q i (ULift.up g ⊗ₜ[k] layerIn k K m i.2 j (ULift.up h ⊗ₜ[k] v)))) x) := by
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q n (m+1) i g]
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=i.1.val) p i.2 n m j h v x]
  change outerMergeN k K (A:=A) (B:=C) (n+m) (p+q)
      (layerIn k K ((n+m)+1) (p+q) (i.1,p+i.2)
        (ULift.up (regrade (concatHeadDegree31 p q i.2) g) ⊗ₜ[k]
          layerIn k K (n+m) (p+i.2) (j.1,p+j.2)
            (ULift.up (regrade (concatHeadDegree31 p i.2 j.2) h) ⊗ₜ[k]
              concatBlock31 k K A B m j.1.val n p j.2 v x))) = _
  rw [outerMergeN_read k K (A:=A) (B:=C) (n+m) (p+q) (i.1,p+i.2) (j.1,p+j.2)]
  rw [outerMergeN_read k K (A:=B) (B:=C) m q i j g h v]
  simp only [map_smul, LinearMap.smul_apply, concatBlock31_succ_pure]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n+m=n+m)
    (concatMergeLeftDegree31 p q) (rfl : p+j.2=p+j.2) j.1]
  rw [concatMergeHeadShift31 k p q i.2]
  simp only [compose_regrade_outer_word, compose_regrade_inner_word, concatHomTransport31_trans]

theorem concatOuterMerge31 (n m : ℕ) (p q : ℤ)
    (y : (block k K B (m+2) C q : Type (u+1))) (x : (block k K A n B p : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) (n+m) (p+q) (concatBlock31 k K A B (m+2) C n p q y x) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatMergeLeftDegree31 p q)
        (concatBlock31 k K A B (m+1) C n p (q+1) (outerMergeN k K (A:=B) (B:=C) m q y) x) := by
  classical
  let F := (outerMergeN k K (A:=A) (B:=C) (n+m) (p+q)).comp ((concatBlock31 k K A B (m+2) C n p q).flip x)
  let G := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatMergeLeftDegree31 p q)).comp
    (((concatBlock31 k K A B (m+1) C n p (q+1)).flip x).comp (outerMergeN k K (A:=B) (B:=C) m q))
  have eq : F = G := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B (m+1) i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro u z
    let lift : (block k K B (m+1) i.1.val i.2 : Type (u+1)) →ₗ[k]
        (block k K B (m+2) C q : Type (u+1)) :=
      (layerIn k K (m+1) q i).comp (TensorProduct.mk k _ _ u)
    have eq' : F.comp lift = G.comp lift := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : OneIdx K => (block k K j.1.val 0 i.1.val (i.2+1-j.2) : Type (u+1)) ⊗[k]
          (block k K B m j.1.val j.2 : Type (u+1)))
      intro j
      apply TensorProduct.ext'
      intro w v
      cases u with
      | up g =>
        cases w with
        | up h => exact concatOuterMerge31_pure k K n m p q i j g h v x
    exact LinearMap.congr_fun eq' z
  exact LinearMap.congr_fun eq y

#print axioms ConcatMergeLeibniz31
#print axioms concatOuterMerge31_pure
#print axioms concatOuterMerge31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
