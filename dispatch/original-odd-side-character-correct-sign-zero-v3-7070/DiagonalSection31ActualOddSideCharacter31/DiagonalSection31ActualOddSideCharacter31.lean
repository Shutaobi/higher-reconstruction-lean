import HigherReconstruction.DiagonalSection31ActualOddSideStep31

/-! Integer powers of the signed period of the same strict odd change;
no chosen square root is introduced. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]

theorem actualOddSideCharacter31 (L : Unary.Strict (oddWeights k I) (oddWeights k J))
    (n : ℤ) (x : Exterior k I) :
    L.e (side n x) = ((lambda L)^n).val • side n (projected L x) := by
  let c := lambda L
  let A (i : ℤ) := L.e (side i x)
  let B (i : ℤ) := (c^i).val • side i (projected L x)
  let T (y : Clifford k J) := c.val • (y * Q k J)
  have inj : Function.Injective T := by
    intro y z h
    have e : y * Q k J = z * Q k J := smul_right_injective _ c.ne_zero h
    have ee := congrArg (fun v : Clifford k J => v * Qi k J) e
    simpa only [mul_assoc,undo.1,mul_one] using ee
  have hA (i : ℤ) : A (i+1) = T (A i) := by
    change L.e (side (i+1) x) = c.val • (L.e (side i x) * Q k J)
    rw [← actualOddSideRightQ31,L.mul,(odd_formula L).2.2.1,mul_smul_comm]
  have hB (i : ℤ) : B (i+1) = T (B i) := by
    change (c^(i+1)).val • side (i+1) (projected L x) =
      c.val • (((c^i).val • side i (projected L x)) * Q k J)
    rw [smul_mul_assoc,actualOddSideRightQ31,smul_smul,zpow_add,zpow_one]
    change ((c^i).val * c.val) • side (i+1) (projected L x) =
      (c.val * (c^i).val) • side (i+1) (projected L x)
    rw [mul_comm]
  have step (i : ℤ) : A i = B i ↔ A (i+1) = B (i+1) := by
    rw [hA,hB]
    exact inj.eq_iff.symm
  change A n = B n
  induction n using Int.induction_on with
  | zero =>
    change L.e (side 0 x) = (c^0).val • side 0 (projected L x)
    rw [actualOddSideZero31,actualOddSideZero31,zpow_zero,show (1:kˣ).val=1 from rfl,
      one_smul,projected_base]
  | succ i ih => exact (step i).mp ih
  | pred i ih =>
    apply (step _).mpr
    rw [sub_add_cancel]
    exact ih

#print axioms actualOddSideCharacter31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
