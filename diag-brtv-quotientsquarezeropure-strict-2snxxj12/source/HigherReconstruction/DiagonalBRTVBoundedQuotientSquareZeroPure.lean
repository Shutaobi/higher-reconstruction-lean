import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeMergeCancellation

/-! The literal length-zero component of the length-one square, tested
on a native balanced pure tensor. No claim about length-one output. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Z (q : ℤ) := (block k K A 0 B q : Type (u+1))

def dZeroBlock (q : ℤ) : Z k K (A:=A) (B:=B) q →ₗ[k] Z k K (A:=A) (B:=B) (q+1) where
  toFun x := ULift.up (delta q x.down)
  map_add' x y := congrArg ULift.up (delta_add q x.down y.down)
  map_smul' c x := congrArg ULift.up (delta_smul q (algebraMap k R c) x.down)

/-- Length-zero sector after the two literal steps from block one. -/
def squareZeroBlock (q : ℤ) :
    (block k K A 1 B q : Type (u+1)) →ₗ[k] Z k K (A:=A) (B:=B) ((q+1)+1) :=
  (dZeroBlock k K (q+1)).comp (mergeOne k K q) +
    (mergeOne k K (q+1)).comp (internalOne k K q)

private def downZ {q : ℤ} (z : Z k K (A:=A) (B:=B) q) : Homogeneous A B q := z.down
private theorem downZ_add {q : ℤ} (x y : Z k K (A:=A) (B:=B) q) :
    downZ k K (x+y) = downZ k K x + downZ k K y := rfl
private theorem downZ_smul {q : ℤ} (c : k) (x : Z k K (A:=A) (B:=B) q) :
    downZ k K (c • x) = algebraMap k R c • downZ k K x := rfl
private theorem downZ_d {q : ℤ} (x : Z k K (A:=A) (B:=B) q) :
    downZ k K (dZeroBlock k K q x) = delta q (downZ k K x) := rfl
private theorem downZ_up {q : ℤ} (x : Homogeneous A B q) :
    downZ k K (ULift.up x) = x := rfl
private theorem downZ_zero {q : ℤ} :
    downZ k K (0 : Z k K (A:=A) (B:=B) q) = 0 := rfl

private theorem regrade_zero_word {p q : ℤ} (h : p = q) :
    regrade h (0 : Homogeneous A B p) = 0 := by
  subst q
  exact regrade_refl_word _

theorem squareZeroBlock_pure (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (f : Homogeneous A i.1.val i.2) :
    squareZeroBlock k K q (onePure k K q i g f) = 0 := by
  let r := q+1-i.2
  have e : (i.2+r)+1 = (q+1)+1 := by dsimp [r]; omega
  have e1 : (q+1)+1-i.2 = r+1 := by dsimp [r]; omega
  have e2 : (q+1)+1-(i.2+1) = r := by dsimp [r]; omega
  have H := congrArg (regrade e) (native_merge_cancellation g f)
  simp only [delta_smul, regrade_add_word, regrade_smul_word, regrade_regrade_word,
    regrade_zero_word] at H
  apply ULift.ext
  change downZ k K (squareZeroBlock k K q (onePure k K q i g f)) = downZ k K 0
  rw [squareZeroBlock, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    internalOne_pure, map_add, map_smul, mergeOne_pure, mergeOne_pure, mergeOne_pure]
  simp only [downZ_add, downZ_smul, downZ_d, downZ_up, downZ_zero, algebraMap_degreeSign_word,
    delta_smul, delta_regrade_word, compose_regrade_outer_word, regrade_regrade_word, smul_smul]
  rw [congrArg (degreeSign R) e1, congrArg (degreeSign R) e2]
  exact H

#print axioms dZeroBlock
#print axioms squareZeroBlock
#print axioms squareZeroBlock_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
