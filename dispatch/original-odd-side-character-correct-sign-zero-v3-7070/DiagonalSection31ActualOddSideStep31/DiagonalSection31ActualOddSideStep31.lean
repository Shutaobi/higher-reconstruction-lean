import HigherReconstruction.OddRoofCovariance
import HigherReconstruction.OddRoofPeriod

/-! The existing Clifford Laurent side is shifted by right multiplication
by its actual odd period. The exponent is any integer. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

theorem actualOddSideZero31 (x : Exterior k I) : side 0 x = base x := by
  change side (2*0) x = base x
  rw [side_even,show period k 0 = 1 from rfl,one_smul]
  rfl

theorem actualOddSideRightQ31 (n : ℤ) (x : Exterior k I) :
    side n x * Q k I = side (n+1) x := by
  have q : Q k I = side 1 (1 : Exterior k I) := by
    change Q k I = side (2*0+1) (1 : Exterior k I)
    rw [side_odd,show period k 0 = 1 from rfl,one_smul]
    rfl
  have h₁ : KoszulWick.sign (1 : Exterior k I) = koszulSign k 0 • (1 : Exterior k I) := by
    rw [map_one,sign_zero,one_smul]
  rw [q,side_mul n 1 0 x 1 h₁,mul_zero,sign_zero,one_smul,mul_one]

#print axioms actualOddSideZero31
#print axioms actualOddSideRightQ31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
