import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareZeroAll

/-! The positive-output component of the literal length-one square on
a native pure tensor. Both repeated-slot terms use the native Hom
square; the two cross terms cancel after exact regrading. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem regrade_zero_pos {C D : BoundedCoh R} {p q : ℤ} (h : p = q) :
    regrade h (0 : Homogeneous C D p) = 0 := by
  subst q
  exact regrade_refl_word _

private theorem onePure_zero_outer (q : ℤ) (i : OneIdx K)
    (f : Homogeneous A i.1.val i.2) :
    onePure k K (B:=B) q i 0 f = 0 := by
  simp only [onePure, show (ULift.up (0 : Homogeneous i.1.val B (q+1-i.2)) :
    (block k K i.1.val 0 B (q+1-i.2) : Type (u+1))) = 0 from rfl,
    TensorProduct.zero_tmul, map_zero]

private theorem onePure_zero_inner (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) :
    onePure k K (A:=A) q i g 0 = 0 := by
  simp only [onePure, show (ULift.up (0 : Homogeneous A i.1.val i.2) :
    (block k K A 0 i.1.val i.2 : Type (u+1))) = 0 from rfl,
    TensorProduct.tmul_zero, map_zero]

theorem internalOne_square_pure (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (f : Homogeneous A i.1.val i.2) :
    internalOne k K (q+1) (internalOne k K q (onePure k K q i g f)) = 0 := by
  rw [internalOne_pure, map_add, map_smul, internalOne_pure, internalOne_pure]
  simp only [delta_regrade_word, regrade_regrade_word, delta_square, regrade_zero_pos,
    onePure_zero_outer, onePure_zero_inner, smul_zero, zero_add, add_zero]
  have e : (q+1)+1-i.2-1 = q+1-i.2 := by omega
  rw [congrArg (degreeSign k) e, ← add_smul]
  rw [(merge_square_signs_word (R:=k) (q+1-i.2)).2.1, zero_smul]

#print axioms internalOne_square_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
