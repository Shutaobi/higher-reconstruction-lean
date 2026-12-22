import HigherReconstruction.DiagonalBRTVBoundedQuotientDTwo

/-! The two crossed internal faces at the same retained word slot on
a native selected outer pure tensor and arbitrary tail. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem internalTwo_cross_selected (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    let d₁ := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
    let g₁ := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
    degreeSign k ((q+1)+1-i.2-1) • layerIn k K 1 ((q+1)+1) (i.1,i.2+1)
      (ULift.up (regrade (show (q+1)+1-i.2 = ((q+1)+1)+1-(i.2+1) by omega) d₁) ⊗ₜ[k]
        internalOne k K i.2 v) +
    degreeSign k (q+1-i.2-1) • layerIn k K 1 ((q+1)+1) (i.1,i.2+1)
      (ULift.up (regrade (show ((q+1)+1-(i.2+1))+1 = ((q+1)+1)+1-(i.2+1) by omega)
        (delta ((q+1)+1-(i.2+1)) g₁)) ⊗ₜ[k] internalOne k K i.2 v) = 0 := by
  dsimp only
  simp only [delta_regrade_word, regrade_regrade_word]
  let w : (block k K A 2 B ((q+1)+1) : Type (u+1)) :=
    layerIn k K 1 ((q+1)+1) (i.1,i.2+1)
      (ULift.up (regrade (show (q+1-i.2)+1 = ((q+1)+1)+1-(i.2+1) by omega)
        (delta (q+1-i.2) g)) ⊗ₜ[k] internalOne k K i.2 v)
  change degreeSign k ((q+1)+1-i.2-1) • w + degreeSign k (q+1-i.2-1) • w = 0
  rw [congrArg (degreeSign k) (show (q+1)+1-i.2-1 = q+1-i.2 by omega),
    degreeSign_pred_word (R:=k) (q+1-i.2), neg_smul, add_neg_cancel]

#print axioms internalTwo_cross_selected

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
