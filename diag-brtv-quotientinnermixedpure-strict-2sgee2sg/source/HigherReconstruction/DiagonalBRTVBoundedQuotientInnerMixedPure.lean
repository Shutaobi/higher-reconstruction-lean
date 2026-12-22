import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMixedTail

/-! Full inner-merge part of the mixed square on a selected outer pure
tensor with arbitrary native length-one tail. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev SliceOne (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
    (block k K A 0 i.1.val i.2 : Type (u+1))

private theorem internalOne_read_slice (q : ℤ) (i : OneIdx K)
    (w : SliceOne k K (A:=A) (B:=B) q i) :
    internalOne k K q (layerIn k K 0 q i w) = outer k K q i w + inner k K q i w := by
  classical
  exact DirectSum.toModule_lof (R:=k) (M:=SliceOne k K (A:=A) (B:=B) q)
    (φ:=fun j => outer k K (A:=A) (B:=B) q j + inner k K (A:=A) (B:=B) q j) i w

private theorem regroup_four {V : Type*} [AddCommMonoid V] (a b c d : V) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  simp only [add_assoc]
  rw [add_left_comm b c d]

theorem innerMixed_selected (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    let w := layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v)
    internalOne k K (q+1) (innerMergeTwo k K q w) +
      innerMergeTwo k K (q+1) (internalTwo k K q w) = 0 := by
  dsimp only
  let g' := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
  let dg := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
  let s := degreeSign k (q+1-i.2-1)
  let a : (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
    s • outer k K (q+1) (i.1,i.2+1) (ULift.up g' ⊗ₜ[k] mergeOne k K i.2 v)
  let b : (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
    s • inner k K (q+1) (i.1,i.2+1) (ULift.up g' ⊗ₜ[k] mergeOne k K i.2 v)
  let c : (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
    innerMergeTwo k K (q+1) (layerIn k K 1 (q+1) i (ULift.up dg ⊗ₜ[k] v))
  let d : (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
    s • innerMergeTwo k K (q+1)
      (layerIn k K 1 (q+1) (i.1,i.2+1) (ULift.up g' ⊗ₜ[k] internalOne k K i.2 v))
  have hf : a+c = 0 := innerMixed_first k K q i g v
  have ht : b+d = 0 := innerMixed_tail k K q i g v
  rw [innerMergeTwo_read, map_smul, internalOne_read_slice, smul_add,
    internalTwo_read, map_add, map_smul]
  change (a+b)+(c+d) = 0
  exact (regroup_four a b c d).trans (by rw [hf, ht, add_zero])

#print axioms innerMixed_selected

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
