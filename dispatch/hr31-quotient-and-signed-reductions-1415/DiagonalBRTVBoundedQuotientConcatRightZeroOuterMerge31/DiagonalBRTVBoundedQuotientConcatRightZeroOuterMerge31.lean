import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMergeN
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeMergeCancellation

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem rightZeroMergeDegree31 (p q : ℤ) : p+(q+1) = (p+q)+1 := by omega

theorem rightZeroOuterMerge31_pure {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ)
    (i j : OneIdx K) (g : Homogeneous i.1.val C (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (v : (block k K B n j.1.val j.2 : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) n (p+q) (rightZeroBlock31 k K f (n+2) q
      (layerIn k K (n+1) q i (ULift.up g ⊗ₜ[k] layerIn k K n i.2 j (ULift.up h ⊗ₜ[k] v)))) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroMergeDegree31 p q)
      (rightZeroBlock31 k K f (n+1) (q+1) (outerMergeN k K (A:=B) (B:=C) n q
        (layerIn k K (n+1) q i (ULift.up g ⊗ₜ[k] layerIn k K n i.2 j (ULift.up h ⊗ₜ[k] v))))) := by
  rw [rightZeroBlock31_succ k K f (n+1) q i g, rightZeroBlock31_succ k K f n i.2 j h v]
  rw [outerMergeN_read k K (A:=A) (B:=C)]
  rw [outerMergeN_read k K (A:=B) (B:=C) n q i j g h v]
  simp only [map_smul, rightZeroBlock31_succ]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (rightZeroMergeDegree31 p q) (rfl : p+j.2=p+j.2) j.1]
  have hs : degreeSign k ((p+q)+1-(p+i.2)) = degreeSign k (q+1-i.2) :=
    congrArg (degreeSign k) (by omega)
  rw [hs]
  simp only [compose_regrade_outer_word, compose_regrade_inner_word, concatHomTransport31_trans]
  rfl

theorem rightZeroOuterMerge31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ)
    (z : (block k K B (n+2) C q : Type (u+1))) :
    outerMergeN k K (A:=A) (B:=C) n (p+q) (rightZeroBlock31 k K f (n+2) q z) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroMergeDegree31 p q)
        (rightZeroBlock31 k K f (n+1) (q+1) (outerMergeN k K (A:=B) (B:=C) n q z)) := by
  classical
  let L := (outerMergeN k K (A:=A) (B:=C) n (p+q)).comp (rightZeroBlock31 k K f (n+2) q)
  let L' := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroMergeDegree31 p q)).comp
    ((rightZeroBlock31 k K (C:=C) f (n+1) (q+1)).comp (outerMergeN k K (A:=B) (B:=C) n q))
  have eq : L = L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B (n+1) i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro g y
    let lift : (block k K B (n+1) i.1.val i.2 : Type (u+1)) →ₗ[k]
        (block k K B (n+2) C q : Type (u+1)) :=
      (layerIn k K (n+1) q i).comp (TensorProduct.mk k _ _ g)
    have eq' : L.comp lift = L'.comp lift := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : OneIdx K => (block k K j.1.val 0 i.1.val (i.2+1-j.2) : Type (u+1)) ⊗[k]
          (block k K B n j.1.val j.2 : Type (u+1)))
      intro j
      apply TensorProduct.ext'
      intro h v
      cases g with
      | up g =>
        cases h with
        | up h => exact rightZeroOuterMerge31_pure k K f n q i j g h v
    exact LinearMap.congr_fun eq' y
  exact LinearMap.congr_fun eq z

#print axioms rightZeroMergeDegree31
#print axioms rightZeroOuterMerge31_pure
#print axioms rightZeroOuterMerge31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
