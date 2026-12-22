import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalTwoDiagonal

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem regroup_internal_zeros {V : Type*} [AddMonoid V] (a b c d : V)
    (ha : a = 0) (hd : d = 0) (hc : b+c = 0) :
    (a+b)+(c+d) = 0 := by rw [ha, hd, zero_add, add_zero, hc]

theorem internalTwo_square_selected (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    internalTwo k K (q+1) (internalTwo k K q
      (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v))) = 0 := by
  rw [internalTwo_read, map_add, map_smul, internalTwo_read, internalTwo_read, smul_add]
  refine regroup_internal_zeros _ _ _ _ ?_ ?_ ?_
  · exact internalTwo_diag_outer k K q i g v
  · exact internalTwo_diag_inner k K q i g v
  · exact internalTwo_cross_selected k K q i g v

#print axioms internalTwo_square_selected

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
