import HigherReconstruction.OddRoofEven
/-! §3.1. The even-period character in all Laurent degrees, including
negative powers. L is the actual strict isomorphism from normalization
(either the direct even branch or LinearRoof.downstairs). -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

theorem period_step (n : ℤ) (x : Exterior k I) :
    Unary.U k I * (period k n • x) = period k (n+1) • x := by
  rw [Unary.U,shift_product,one_mul,add_comm]

theorem step_injective (c : kˣ) :
    Function.Injective (fun x : Exterior k I => c.val • (Unary.U k I * x)) := by
  intro x y h
  have t := smul_right_injective _ c.ne_zero h
  change Unary.U k I * x = Unary.U k I * y at t
  rw [Unary.U,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul] at t
  have q := congrArg (fun z : Exterior k I => period k (-1) • z) t
  exact (undo 1 x).symm.trans (q.trans (undo 1 y))

theorem semilinear (n : ℤ) (x : Exterior k I) :
    L.e (period k n • x) = ((evenScalar L)^n).val • period k n • L.e x := by
  let A (i : ℤ) := L.e (period k i • x)
  let B (i : ℤ) := ((evenScalar L)^i).val • period k i • L.e x
  let T (z : Exterior k J) := (evenScalar L).val • (Unary.U k J * z)
  have hA (i : ℤ) : A (i+1) = T (A i) := by
    unfold A T
    rw [← period_step,L.mul,(even_formula L).2.2.1,smul_mul_assoc]
  have hB (i : ℤ) : B (i+1) = T (B i) := by
    unfold B T
    rw [zpow_add,zpow_one,mul_smul_comm,period_step,smul_smul]
    change (((evenScalar L)^i).val * (evenScalar L).val) • _ = _
    rw [mul_comm]
  have pred (i : ℤ) : A i = B i ↔ A (i+1) = B (i+1) := by
    rw [hA,hB]
    exact (step_injective (I:=J) (evenScalar L)).eq_iff.symm
  change A n = B n
  induction n using Int.induction_on with
  | zero =>
    unfold A B
    rw [show period k 0 = 1 from rfl,zpow_zero,one_smul,one_smul,show (1:kˣ).val = 1 from rfl,one_smul]
  | succ i ih => exact (pred _).mp ih
  | pred i ih =>
    apply (pred _).mpr
    rw [sub_add_cancel]
    exact ih

variable (P : Palette k I) (R : Palette k J)
abbrev letters := Unary.Taylor.linear P.evenFrame R.evenFrame L

theorem shift_equiv (n : ℤ) (x : A P) :
    letters L P R (shift n x) = ((evenScalar L)^n).val • shift n (letters L P R x) := by
  obtain ⟨y,rfl⟩ := P.basic.repr.surjective x
  have e (z : Exterior k I) : letters L P R (P.basic.repr z) = R.basic.repr (L.e z) := by
    change R.basic.repr (L.e (P.basic.repr.symm (P.basic.repr z))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [P.shift_basic,e,e,R.shift_basic,semilinear,map_smul]

#print axioms step_injective
#print axioms semilinear
#print axioms shift_equiv
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
