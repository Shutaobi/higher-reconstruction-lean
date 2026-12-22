import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeLawShape31
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeMergeCancellation
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private theorem concatJunctionLayerHeadSMul31 (n : ℕ) (q : ℤ) (i : OneIdx K)
    (a : k) (g : Homogeneous i.1.val C (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    layerIn k K n q i (ULift.up (algebraMap k R a • g) ⊗ₜ[k] v) =
      a • layerIn k K n q i (ULift.up g ⊗ₜ[k] v) := by
  let F : (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) →ₗ[k] (block k K A (n+1) C q : Type (u+1)) :=
    (layerIn k K n q i).comp ((TensorProduct.mk k _ _).flip v)
  let u : (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) := ULift.up g
  exact map_smul F a u

theorem concatOuterJunction31_pure (n : ℕ) (p q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val C (q+1-i.2)) (h : Homogeneous B i.1.val i.2)
    (a : Homogeneous j.1.val B (p+1-j.2)) (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) n (p+q)
      (concatBlock31 k K A B 1 C (n+1) p q
        (layerIn k K 0 q i (ULift.up g ⊗ₜ[k] ULift.up h))
        (layerIn k K n p j (ULift.up a ⊗ₜ[k] v))) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeLeftDegree31 p q)
      (concatBlock31 k K A B 0 C (n+1) p (q+1)
        (mergeN k K B 0 C q (layerIn k K 0 q i (ULift.up g ⊗ₜ[k] ULift.up h)))
        (layerIn k K n p j (ULift.up a ⊗ₜ[k] v))) := by
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q (n+1) 0 i g (ULift.up h)]
  rw [concatBlock31_zero k K (A:=A) (B:=B) (C:=i.1.val) p i.2 (n+1) h]
  rw [postBlock31_pure k K (A:=A) h p n j a v]
  rw [outerMergeN_read k K (A:=A) (B:=C) n (p+q) (i.1,p+i.2) j]
  change _ = concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeLeftDegree31 p q)
    (concatBlock31 k K A B 0 C (n+1) p (q+1) (mergeN k K B 0 C q (onePure k K q i g h))
      (layerIn k K n p j (ULift.up a ⊗ₜ[k] v)))
  rw [mergeN_zero k K (A:=B) (B:=C), mergeOne_pure k K (A:=B) (B:=C)]
  rw [concatBlock31_zero k K (A:=A) (B:=B) (C:=C) p (q+1) (n+1)]
  rw [postBlock31_pure k K (A:=A) (B:=B) (C:=C)]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (concatMergeLeftDegree31 p q) (rfl : j.2=j.2) j.1]
  rw [concatMergeHeadShift31 k p q i.2]
  rw [comp_smul_left (algebraMap k R (degreeSign k (q+1-i.2)))
    (regrade (show i.2+(q+1-i.2) = q+1 by omega) (compose g h)) a]
  simp only [regrade_smul_word, compose_regrade_outer_word,
    compose_regrade_inner_word, concatHomTransport31_trans]
  rw [concatJunctionLayerHeadSMul31 k K (A:=A) (C:=C) n ((p+q)+1) (j.1,j.2)]
  have hv : concatBlockTransport31 k K (A:=A) (B:=j.1.val) (rfl : n=n) (rfl : j.2=j.2) v = v := rfl
  rw [hv]
  rw [compose_assoc g h a]
  simp only [concatHomTransport31_trans]

theorem concatOuterJunction31 (n : ℕ) (p q : ℤ)
    (y : (block k K B 1 C q : Type (u+1))) (x : (block k K A (n+1) B p : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) n (p+q) (concatBlock31 k K A B 1 C (n+1) p q y x) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeLeftDegree31 p q)
        (concatBlock31 k K A B 0 C (n+1) p (q+1) (mergeN k K B 0 C q y) x) := by
  classical
  let F := (outerMergeN k K (A:=A) (B:=C) n (p+q)).comp ((concatBlock31 k K A B 1 C (n+1) p q).flip x)
  let G := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeLeftDegree31 p q)).comp
    (((concatBlock31 k K A B 0 C (n+1) p (q+1)).flip x).comp (mergeN k K B 0 C q))
  have eq : F = G := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B 0 i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro u w
    cases u with
    | up g =>
      cases w with
      | up h =>
        let Y := layerIn k K (A:=B) (B:=C) 0 q i (ULift.up g ⊗ₜ[k] ULift.up h)
        let Fx := (outerMergeN k K (A:=A) (B:=C) n (p+q)).comp (concatBlock31 k K A B 1 C (n+1) p q Y)
        let Gx := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeLeftDegree31 p q)).comp
          (concatBlock31 k K A B 0 C (n+1) p (q+1) (mergeN k K B 0 C q Y))
        have eqx : Fx = Gx := by
          apply DirectSum.linearMap_ext (R:=k)
            (M:=fun j : OneIdx K => (block k K j.1.val 0 B (p+1-j.2) : Type (u+1)) ⊗[k]
              (block k K A n j.1.val j.2 : Type (u+1)))
          intro j
          apply TensorProduct.ext'
          intro a v
          cases a with
          | up a => exact concatOuterJunction31_pure k K n p q i j g h a v
        exact LinearMap.congr_fun eqx x
  exact LinearMap.congr_fun eq y

#print axioms concatOuterJunction31_pure
#print axioms concatOuterJunction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
