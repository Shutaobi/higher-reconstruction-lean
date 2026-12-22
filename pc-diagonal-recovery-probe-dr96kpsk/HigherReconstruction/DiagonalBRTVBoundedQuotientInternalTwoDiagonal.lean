import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalTwoCross

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem diag_regrade_zero {X Y : BoundedCoh R} {p r : ℤ} (e : p = r) :
    regrade e (0 : Homogeneous X Y p) = 0 := by
  subst r
  exact regrade_refl_word _

private theorem diag_insert_zero_left (q : ℤ) (i : OneIdx K)
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    layerIn k K 1 q i
      (ULift.up (0 : Homogeneous i.1.val B (q+1-i.2)) ⊗ₜ[k] v) = 0 := by
  have h : (ULift.up (0 : Homogeneous i.1.val B (q+1-i.2)) :
      block k K i.1.val 0 B (q+1-i.2)) = 0 := rfl
  exact (congrArg (fun x : block k K i.1.val 0 B (q+1-i.2) =>
    layerIn k K 1 q i (x ⊗ₜ[k] v)) h).trans (by
      rw [TensorProduct.zero_tmul, map_zero])

theorem internalTwo_diag_outer (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    let dg := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
    layerIn k K 1 ((q+1)+1) i
      (ULift.up (regrade (show ((q+1)+1-i.2)+1 = ((q+1)+1)+1-i.2 by omega)
        (delta ((q+1)+1-i.2) dg)) ⊗ₜ[k] v) = 0 := by
  dsimp only
  rw [delta_regrade_word, delta_square, diag_regrade_zero, diag_regrade_zero]
  exact diag_insert_zero_left k K ((q+1)+1) i v

theorem internalTwo_diag_inner (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    let g₁ := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
    degreeSign k (q+1-i.2-1) •
      (degreeSign k ((q+1)+1-(i.2+1)-1) • layerIn k K 1 ((q+1)+1) (i.1,(i.2+1)+1)
        (ULift.up (regrade (show (q+1)+1-(i.2+1) = ((q+1)+1)+1-((i.2+1)+1) by omega)
          g₁) ⊗ₜ[k] internalOne k K (i.2+1) (internalOne k K i.2 v))) = 0 := by
  dsimp only
  have h := LinearMap.congr_fun (internalOne_square k K (A:=A) (B:=i.1.val) i.2) v
  change internalOne k K (i.2+1) (internalOne k K i.2 v) = 0 at h
  rw [h, TensorProduct.tmul_zero, map_zero, smul_zero, smul_zero]

#print axioms internalTwo_diag_outer
#print axioms internalTwo_diag_inner

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
