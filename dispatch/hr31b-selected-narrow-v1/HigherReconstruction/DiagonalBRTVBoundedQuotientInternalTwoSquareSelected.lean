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

private theorem expand_split {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module k V] [Module k W] (L : V →ₗ[k] W) (x y : V) (s : k)
    (a b c d : W) (hx : L x = a+b) (hy : L y = c+d) :
    L (x+s • y) = (a+b)+(s • c+s • d) := by
  rw [map_add, map_smul, hx, hy, smul_add]

theorem internalTwo_square_selected (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    internalTwo k K (q+1) (internalTwo k K q
      (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v))) = 0 := by
  let d := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
  let g' := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
  have h₀ := internalTwo_read k K (A:=A) (B:=B) q i g v
  have h₁ := internalTwo_read k K (A:=A) (B:=B) (q+1) i d v
  have h₂ := internalTwo_read k K (A:=A) (B:=B) (q+1) (i.1,i.2+1) g'
    (internalOne k K i.2 v)
  refine (congrArg (internalTwo k K (A:=A) (B:=B) (q+1)) h₀).trans ?_
  refine (expand_split k (internalTwo k K (A:=A) (B:=B) (q+1)) _ _ _ _ _ _ _ h₁ h₂).trans ?_
  refine regroup_internal_zeros _ _ _ _ ?_ ?_ ?_
  · exact internalTwo_diag_outer k K q i g v
  · exact internalTwo_diag_inner k K q i g v
  · exact internalTwo_cross_selected k K q i g v

#print axioms internalTwo_square_selected

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
