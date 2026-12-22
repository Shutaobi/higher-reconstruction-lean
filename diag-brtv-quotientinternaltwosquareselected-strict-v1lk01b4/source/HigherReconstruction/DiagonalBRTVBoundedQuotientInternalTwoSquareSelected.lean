import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalTwoCross

/-! The length-preserving square on a selected native outer pure tensor,
with arbitrary length-one tail. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem zero_regrade {C D : BoundedCoh R} {p r : ℤ} (e : p = r) :
    regrade e (0 : Homogeneous C D p) = 0 := by
  subst r
  exact regrade_refl_word _

private theorem up_zero (C D : BoundedCoh R) (r : ℤ) :
    (ULift.up (0 : Homogeneous C D r) : (block k K C 0 D r : Type (u+1))) = 0 := rfl

private theorem regroup_internal {V : Type*} [AddMonoid V] (a b c d : V)
    (ha : a = 0) (hd : d = 0) (hc : b+c = 0) :
    (a+b)+(c+d) = 0 := by rw [ha, hd, zero_add, add_zero, hc]

theorem internalTwo_square_selected (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    internalTwo k K (q+1) (internalTwo k K q
      (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v))) = 0 := by
  let d₁ := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
  let g₁ := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
  let j : OneIdx K := (i.1,i.2+1)
  let j' : OneIdx K := (i.1,(i.2+1)+1)
  let a : (block k K A 2 B ((q+1)+1) : Type (u+1)) :=
    layerIn k K 1 ((q+1)+1) i
      (ULift.up (regrade (show ((q+1)+1-i.2)+1 = ((q+1)+1)+1-i.2 by omega)
        (delta ((q+1)+1-i.2) d₁)) ⊗ₜ[k] v)
  let b : (block k K A 2 B ((q+1)+1) : Type (u+1)) :=
    degreeSign k ((q+1)+1-i.2-1) • layerIn k K 1 ((q+1)+1) j
      (ULift.up (regrade (show (q+1)+1-i.2 = ((q+1)+1)+1-(i.2+1) by omega) d₁) ⊗ₜ[k]
        internalOne k K i.2 v)
  let c : (block k K A 2 B ((q+1)+1) : Type (u+1)) :=
    degreeSign k (q+1-i.2-1) • layerIn k K 1 ((q+1)+1) j
      (ULift.up (regrade (show ((q+1)+1-(i.2+1))+1 = ((q+1)+1)+1-(i.2+1) by omega)
        (delta ((q+1)+1-(i.2+1)) g₁)) ⊗ₜ[k] internalOne k K i.2 v)
  let d : (block k K A 2 B ((q+1)+1) : Type (u+1)) :=
    degreeSign k (q+1-i.2-1) •
      (degreeSign k ((q+1)+1-(i.2+1)-1) • layerIn k K 1 ((q+1)+1) j'
        (ULift.up (regrade (show (q+1)+1-(i.2+1) = ((q+1)+1)+1-((i.2+1)+1) by omega)
          g₁) ⊗ₜ[k] internalOne k K (i.2+1) (internalOne k K i.2 v)))
  have ha : a = 0 := by
    dsimp only [a, d₁]
    rw [delta_regrade_word, delta_square, zero_regrade, zero_regrade,
      up_zero k K, TensorProduct.zero_tmul, map_zero]
  have hd : d = 0 := by
    have h := LinearMap.congr_fun (internalOne_square k K (A:=A) (B:=i.1.val) i.2) v
    change internalOne k K (i.2+1) (internalOne k K i.2 v) = 0 at h
    dsimp only [d]
    rw [h, TensorProduct.tmul_zero, map_zero, smul_zero, smul_zero]
  have hc : b+c = 0 := internalTwo_cross_selected k K q i g v
  rw [internalTwo_read, map_add, map_smul, internalTwo_read, internalTwo_read, smul_add]
  change (a+b)+(c+d) = 0
  exact regroup_internal a b c d ha hd hc

#print axioms internalTwo_square_selected

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
