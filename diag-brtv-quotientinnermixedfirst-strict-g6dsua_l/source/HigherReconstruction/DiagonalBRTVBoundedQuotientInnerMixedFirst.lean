import HigherReconstruction.DiagonalBRTVBoundedQuotientDTwo

/-! For the inner contraction, differentiating the untouched outer arrow
anticommutes with the merge. The tail can be any element of its native
length-one block. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem innerMixed_first (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    degreeSign k (q+1-i.2-1) • outer k K (q+1) (i.1,i.2+1)
      (ULift.up (regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g) ⊗ₜ[k]
        mergeOne k K i.2 v) +
      innerMergeTwo k K (q+1) (layerIn k K 1 (q+1) i
        (ULift.up (regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega)
          (delta (q+1-i.2) g)) ⊗ₜ[k] v)) = 0 := by
  let f : Homogeneous A i.1.val (i.2+1) := (mergeOne k K i.2 v).down
  have eta (x : (block k K A 0 i.1.val (i.2+1) : Type (u+1))) :
      x = ULift.up x.down := by
    cases x
    rfl
  have er : mergeOne k K i.2 v =
      (ULift.up f : block k K A 0 i.1.val (i.2+1)) :=
    eta (mergeOne k K i.2 v)
  conv_lhs => lhs; rw [er, outer_pure]
  rw [innerMergeTwo_read, er]
  simp only [delta_regrade_word, regrade_regrade_word]
  let u : (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
    onePure k K ((q+1)+1) (i.1,i.2+1)
      (regrade (show (q+1-i.2)+1 = ((q+1)+1)+1-(i.2+1) by omega)
        (delta (q+1-i.2) g)) f
  change degreeSign k (q+1-i.2-1) • u + degreeSign k ((q+1)+1-i.2-1) • u = 0
  rw [congrArg (degreeSign k) (show (q+1)+1-i.2-1 = q+1-i.2 by omega),
    degreeSign_pred_word (R:=k) (q+1-i.2), neg_smul, neg_add_cancel]

#print axioms innerMixed_first

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
