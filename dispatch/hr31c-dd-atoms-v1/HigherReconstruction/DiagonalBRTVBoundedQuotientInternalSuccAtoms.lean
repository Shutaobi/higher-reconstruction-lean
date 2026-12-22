import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalSucc

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem dd_regrade_zero {X Y : BoundedCoh R} {p r : ℤ} (e : p = r) :
    regrade e (0 : Homogeneous X Y p) = 0 := by
  subst r
  exact regrade_refl_word _

private theorem dd_zero_head (n : ℕ) (q : ℤ) (i : OneIdx K)
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    layerIn k K (A:=A) (B:=B) n q i
      (ULift.up (0 : Homogeneous i.1.val B (q+1-i.2)) ⊗ₜ[k] v) = 0 := by
  have h : (ULift.up (0 : Homogeneous i.1.val B (q+1-i.2)) :
      block k K i.1.val 0 B (q+1-i.2)) = 0 := rfl
  exact (congrArg (fun x : block k K i.1.val 0 B (q+1-i.2) =>
    layerIn k K (A:=A) (B:=B) n q i (x ⊗ₜ[k] v)) h).trans (by
      rw [TensorProduct.zero_tmul, map_zero])

theorem internalSucc_diag_outer (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    let dg := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
    layerIn k K (A:=A) (B:=B) n ((q+1)+1) i
      (ULift.up (regrade (show ((q+1)+1-i.2)+1 = ((q+1)+1)+1-i.2 by omega)
        (delta ((q+1)+1-i.2) dg)) ⊗ₜ[k] v) = 0 := by
  dsimp only
  rw [delta_regrade_word, delta_square, dd_regrade_zero, dd_regrade_zero]
  exact dd_zero_head k K (A:=A) (B:=B) n ((q+1)+1) i v

theorem internalSucc_diag_inner (n : ℕ) (D : TailD k K (A:=A) n)
    (hD : ∀ X r, (D X (r+1)).comp (D X r) = 0)
    (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    let g₁ := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
    degreeSign k (q+1-i.2-1) •
      (degreeSign k ((q+1)+1-(i.2+1)-1) • layerIn k K (A:=A) (B:=B) n ((q+1)+1) (i.1,(i.2+1)+1)
        (ULift.up (regrade (show (q+1)+1-(i.2+1) = ((q+1)+1)+1-((i.2+1)+1) by omega)
          g₁) ⊗ₜ[k] D i.1.val (i.2+1) (D i.1.val i.2 v))) = 0 := by
  dsimp only
  have h : D i.1.val (i.2+1) (D i.1.val i.2 v) = 0 :=
    LinearMap.congr_fun (hD i.1.val i.2) v
  rw [h, TensorProduct.tmul_zero, map_zero, smul_zero, smul_zero]

theorem internalSucc_cross_selected (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (dv : (block k K A n i.1.val (i.2+1) : Type (u+1))) :
    let d₁ := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
    let g₁ := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
    degreeSign k ((q+1)+1-i.2-1) • layerIn k K (A:=A) (B:=B) n ((q+1)+1) (i.1,i.2+1)
      (ULift.up (regrade (show (q+1)+1-i.2 = ((q+1)+1)+1-(i.2+1) by omega) d₁) ⊗ₜ[k] dv) +
    degreeSign k (q+1-i.2-1) • layerIn k K (A:=A) (B:=B) n ((q+1)+1) (i.1,i.2+1)
      (ULift.up (regrade (show ((q+1)+1-(i.2+1))+1 = ((q+1)+1)+1-(i.2+1) by omega)
        (delta ((q+1)+1-(i.2+1)) g₁)) ⊗ₜ[k] dv) = 0 := by
  dsimp only
  simp only [delta_regrade_word, regrade_regrade_word]
  let w : (block k K A (n+1) B ((q+1)+1) : Type (u+1)) :=
    layerIn k K (A:=A) (B:=B) n ((q+1)+1) (i.1,i.2+1)
      (ULift.up (regrade (show (q+1-i.2)+1 = ((q+1)+1)+1-(i.2+1) by omega)
        (delta (q+1-i.2) g)) ⊗ₜ[k] dv)
  change degreeSign k ((q+1)+1-i.2-1) • w + degreeSign k (q+1-i.2-1) • w = 0
  rw [congrArg (degreeSign k) (show (q+1)+1-i.2-1 = q+1-i.2 by omega),
    degreeSign_pred_word (R:=k) (q+1-i.2), neg_smul, add_neg_cancel]

#print axioms internalSucc_diag_outer
#print axioms internalSucc_diag_inner
#print axioms internalSucc_cross_selected
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
