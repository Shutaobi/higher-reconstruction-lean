import HigherReconstruction.OddRoofLabels
import HigherReconstruction.HHBarUnfoldLaurent

/-! Remark3.3 actual central period translation through physical Clifford
multiplication and the recorded two-state frames. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.Characteristic.DiagonalBar
variable {k I T : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 900000

omit [CharZero k] in
theorem actual_period_shift_atom33 (z : E P) (n : ℤ) :
    Characteristic.Unfold.shift n (atom P z) = atom P (z.1,z.2+n) := by
  simp only [atom,letter₀,Characteristic.Unfold.shift_single]

/-- Same physical odd product, arbitrary finite right operand; no degree
condition on the operand and no alteration of its Clifford multiplication. -/
theorem actual_odd_mul_period_right33 (a : E P) (n : ℤ) (y : A P) :
    (d P).mul (atom P a) (Characteristic.Unfold.shift n y) =
      Characteristic.Unfold.shift n ((d P).mul (atom P a) y) := by
  induction y using letter_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul r y hy => simp only [map_smul,hy]
  | basis b =>
    change (d P).mul (atom P a) (Characteristic.Unfold.shift n (atom P b)) =
      Characteristic.Unfold.shift n ((d P).mul (atom P a) (atom P b))
    rw [actual_period_shift_atom33,product,product,map_smul,shift_join]
    simp only [add_assoc]

/-- On the left it is exactly even q-shifts, i.e. central u^n powers,
which commute with the actual crossing signs. -/
theorem actual_odd_mul_period_left33 (a b : E P) (n : ℤ) :
    (d P).mul (Characteristic.Unfold.shift (2*n) (atom P a)) (atom P b) =
      Characteristic.Unfold.shift (2*n) ((d P).mul (atom P a) (atom P b)) := by
  rw [actual_period_shift_atom33,product,product,map_smul,shift_join]
  have hs : (a.2+2*n)*(P.g b.1+1) =
      a.2*(P.g b.1+1) + 2*(n*(P.g b.1+1)) := by ring
  have he : (a.2+2*n)+b.2 = a.2+b.2+2*n := by omega
  rw [hs,sign_even,he]

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem actual_first_period33 (i : Bool) (a : T × ℤ) (n : ℤ) :
    first i (a.1,a.2+2*n) = first i a := by
  simp only [first,turn_add,turn_even]

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem actual_moveLabel_period33 (i : Bool) (a : T × ℤ) (n : ℤ) :
    moveLabel i (a.1,a.2+2*n) =
      ((moveLabel i a).1,(moveLabel i a).2+2*n) := by
  rw [moveLabel,actual_first_period33,moveLabel,adjusted,adjusted]
  apply Prod.ext
  · rfl
  · dsimp only
    omega

omit [CharZero k] in
theorem actual_sy_period33 (i j : Bool) (a : E P) (n : ℤ) :
    sy P i j (a.1,a.2+2*n) = sy P i j a := by
  simp only [sy,sx,adjusted,gr,wt,step,one_mul]
  have e : P.g a.1 + (bit i + (a.2+2*n) - bit j) + 1 =
      P.g a.1 + (bit i+a.2-bit j)+1 + 2*n := by omega
  rw [e,sign_even]

#print axioms actual_odd_mul_period_right33
#print axioms actual_odd_mul_period_left33
#print axioms actual_moveLabel_period33
#print axioms actual_sy_period33
end HigherReconstruction.OddRoof.Taylor.Prism
