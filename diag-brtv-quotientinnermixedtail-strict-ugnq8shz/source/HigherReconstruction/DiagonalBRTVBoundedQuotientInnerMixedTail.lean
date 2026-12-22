import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMixedFirst

/-! The adjacent inner pair in the mixed length-two square is the
already checked length-one zero-output square on its actual tail.
Both prefix signs survive each order. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem innerMixed_tail (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    let g' := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
    degreeSign k (q+1-i.2-1) • inner k K (q+1) (i.1,i.2+1)
      (ULift.up g' ⊗ₜ[k] mergeOne k K i.2 v) +
    degreeSign k (q+1-i.2-1) • innerMergeTwo k K (q+1)
      (layerIn k K 1 (q+1) (i.1,i.2+1)
        (ULift.up g' ⊗ₜ[k] internalOne k K i.2 v)) = 0 := by
  dsimp only
  let f : Homogeneous A i.1.val (i.2+1) := (mergeOne k K i.2 v).down
  have eta (x : (block k K A 0 i.1.val (i.2+1) : Type (u+1))) :
      x = ULift.up x.down := by
    cases x
    rfl
  have er : mergeOne k K i.2 v =
      (ULift.up f : block k K A 0 i.1.val (i.2+1)) := eta (mergeOne k K i.2 v)
  conv_lhs => lhs; rw [er, inner_pure]
  rw [innerMergeTwo_read]
  simp only [regrade_regrade_word]
  let L : (block k K A 0 i.1.val ((i.2+1)+1) : Type (u+1)) →ₗ[k]
      (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
    (layerIn k K 0 ((q+1)+1) (i.1,(i.2+1)+1)).comp
      (TensorProduct.mk k _ _
        (ULift.up (regrade (show q+1-i.2 = ((q+1)+1)+1-((i.2+1)+1) by omega) g)))
  let a := degreeSign k (q+1-i.2-1)
  let b := degreeSign k ((q+1)+1-(i.2+1)-1)
  change a • (b • L (dZeroBlock k K (i.2+1) (mergeOne k K i.2 v))) +
    a • (b • L (mergeOne k K (i.2+1) (internalOne k K i.2 v))) = 0
  rw [← smul_add, ← smul_add, ← map_add]
  have hh := LinearMap.congr_fun (squareZeroBlock_zero k K (A:=A) (B:=i.1.val) i.2) v
  change dZeroBlock k K (i.2+1) (mergeOne k K i.2 v) +
    mergeOne k K (i.2+1) (internalOne k K i.2 v) = 0 at hh
  rw [hh, map_zero, smul_zero, smul_zero]

#print axioms innerMixed_tail

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
