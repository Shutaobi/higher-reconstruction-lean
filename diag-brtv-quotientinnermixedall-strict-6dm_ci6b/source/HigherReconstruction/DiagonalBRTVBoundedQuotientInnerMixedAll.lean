import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMixedPure

/-! The inner-merge mixed identity on the entire native length-two block. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev SliceTwo (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
    (block k K A 1 i.1.val i.2 : Type (u+1))

theorem innerMixed_all (q : ℤ) :
    (internalOne k K (q+1)).comp (innerMergeTwo k K (A:=A) (B:=B) q) +
      (innerMergeTwo k K (q+1)).comp (internalTwo k K q) = 0 := by
  classical
  apply DirectSum.linearMap_ext (R:=k) (M:=SliceTwo k K (A:=A) (B:=B) q)
  intro i
  apply TensorProduct.ext'
  intro x v
  cases x with
  | up g =>
    change internalOne k K (q+1)
        (innerMergeTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v))) +
      innerMergeTwo k K (q+1)
        (internalTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v))) = 0
    exact innerMixed_selected k K q i g v

#print axioms innerMixed_all

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
