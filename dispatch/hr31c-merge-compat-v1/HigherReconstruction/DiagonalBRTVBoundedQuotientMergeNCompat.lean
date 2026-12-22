import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeN
import HigherReconstruction.DiagonalBRTVBoundedQuotientDTwo
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev LowMergeTail (A : BoundedCoh R) : LowerTail k K A 0 :=
  fun (X : BoundedCoh R) (r : ℤ) => mergeOne k K (A:=A) (B:=X) r

private theorem innerMergeSuccN_zero (q : ℤ) :
    innerMergeSuccN k K (A:=A) (B:=B) 0 (LowMergeTail k K A) q = innerMergeTwo k K q := by
  classical
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A 1 i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x v
  cases x with
  | up g =>
    change innerMergeSuccN k K (A:=A) (B:=B) 0 (LowMergeTail k K A) q
      (layerIn k K (A:=A) (B:=B) 1 q i (ULift.up g ⊗ₜ[k] v)) =
        innerMergeTwo k K q (layerIn k K (A:=A) (B:=B) 1 q i (ULift.up g ⊗ₜ[k] v))
    exact (innerMergeSuccN_read k K (A:=A) (B:=B) 0 (LowMergeTail k K A) q i g v).trans
      (innerMergeTwo_read k K (A:=A) (B:=B) q i g v).symm

theorem mergeN_zero (q : ℤ) :
    mergeN k K A 0 B q = mergeOne k K q := rfl

theorem mergeN_one (q : ℤ) :
    mergeN k K A 1 B q = mergeTwo k K q := by
  change outerMergeN k K (A:=A) (B:=B) 0 q +
      innerMergeSuccN k K (A:=A) (B:=B) 0 (LowMergeTail k K A) q =
    outerMergeTwo k K q + innerMergeTwo k K q
  exact congrArg₂ (· + ·) (outerMergeN_zero k K (A:=A) (B:=B) q)
    (innerMergeSuccN_zero k K (A:=A) (B:=B) q)

#print axioms mergeN_zero
#print axioms mergeN_one
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
