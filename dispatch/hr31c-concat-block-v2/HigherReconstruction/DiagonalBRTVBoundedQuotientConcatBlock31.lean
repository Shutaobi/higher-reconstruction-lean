import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatSucc31
import HigherReconstruction.DiagonalBRTVBoundedQuotientPostBlockZero31Curry

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

def concatBlock31 (A B : BoundedCoh R) :
    (m : ℕ) → (C : BoundedCoh R) → (n : ℕ) → (p q : ℤ) →
      (block k K B m C q : Type (u+1)) →ₗ[k]
        (block k K A n B p : Type (u+1)) →ₗ[k]
          (block k K A (n+m) C (p+q) : Type (u+1))
  | 0, C, n, p, q => postBlock31Curried k K (A:=A) (B:=B) (C:=C) q p n
  | m+1, C, n, p, q =>
      concatSucc31 k K (A:=A) (B:=B) (C:=C) p q n m
        (fun X r => concatBlock31 A B m X n p r)

variable {A B C : BoundedCoh R}

theorem concatBlock31_zero (p q : ℤ) (n : ℕ) (g : Homogeneous B C q)
    (x : (block k K A n B p : Type (u+1))) :
    concatBlock31 k K A B 0 C n p q (ULift.up g) x =
      postBlock31 k K (A:=A) g p n x := rfl

theorem concatBlock31_succ_pure (p q : ℤ) (n m : ℕ) (i : OneIdx K)
    (g : Homogeneous i.1.val C (q+1-i.2)) (x : (block k K B m i.1.val i.2 : Type (u+1)))
    (y : (block k K A n B p : Type (u+1))) :
    concatBlock31 k K A B (m+1) C n p q (layerIn k K m q i (ULift.up g ⊗ₜ[k] x)) y =
      layerIn k K (n+m) (p+q) (i.1,p+i.2)
        (ULift.up (regrade (concatHeadDegree31 p q i.2) g) ⊗ₜ[k]
          concatBlock31 k K A B m i.1.val n p i.2 x y) := by
  exact concatSucc31_pure k K p q n m
    (fun X r => concatBlock31 k K A B m X n p r) i g x y

#print axioms concatBlock31
#print axioms concatBlock31_zero
#print axioms concatBlock31_succ_pure
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
