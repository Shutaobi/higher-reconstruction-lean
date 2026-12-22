import Mathlib.Data.Complex.Basic

/-! The two odd-period choices in frozen Proposition 3.1 are the
single literal complex number i. There is no arbitrary-field
square-root assertion. -/
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data

theorem section31ComplexNegativeOneRoot31 : ∃ a : ℂ, a*a = -1 :=
  ⟨Complex.I, Complex.I_mul_I⟩

theorem section31ComplexOddRoot31 (odd : Bool) :
    odd = true → ∃ a : ℂ, a*a = -1 := fun _ => section31ComplexNegativeOneRoot31

#print axioms section31ComplexNegativeOneRoot31
#print axioms section31ComplexOddRoot31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
