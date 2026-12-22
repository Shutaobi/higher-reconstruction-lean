import HigherReconstruction.ContactHKREuler

/-! The actual first period coordinate of HKR: a normalized derivation on
all even exterior-Laurent elements, with its value on the period fixed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem euler_mul (x y : Exterior k I) :
    euler P (x*y) = euler P x*y + x*euler P y := by
  have Hb (b : P.S × ℤ) :
      (euler P).comp (LinearMap.mulLeft k (P.basic b)) =
        LinearMap.mulLeft k (euler P (P.basic b)) +
          (LinearMap.mulLeft k (P.basic b)).comp (euler P) := by
    apply P.basic.ext
    intro a
    exact euler_basis_mul P b a
  have H :
      (euler P).comp (LinearMap.mulRight k y) =
        (LinearMap.mulRight k y).comp (euler P) + LinearMap.mulRight k (euler P y) := by
    apply P.basic.ext
    intro b
    exact LinearMap.congr_fun (Hb b) y
  exact LinearMap.congr_fun H x

theorem euler_unit : euler P 1 = 0 := by
  have E : P.basic (P.u,0) = 1 := P.evenFrame.one
  rw [← E,euler_basis]
  simp

theorem euler_on_period (n : ℤ) :
    euler P (period k n • (1:Exterior k I)) = (n:k) • (period k n • (1:Exterior k I)) := by
  rw [euler_period,euler_unit,smul_zero,zero_add]

#print axioms euler_mul
#print axioms euler_on_period
end HigherReconstruction.ContactFormal.HKR
