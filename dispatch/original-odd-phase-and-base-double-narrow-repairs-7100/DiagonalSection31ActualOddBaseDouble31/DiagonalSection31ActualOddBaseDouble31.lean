import HigherReconstruction.OddRoofCovariance
import HigherReconstruction.HHBarUnfoldCliff

/-! The frozen base square is the double map on the exact native
Laurent labels. This does not assert injectivity of restriction on
arbitrary fixed cochains. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarDesuspension
open HigherReconstruction.BarMarked
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CharZero k] in
theorem actualOddPushDouble31 {A : Type*} :
    push (k:=k) (twice (T:=A)) zeroQ = HigherReconstruction.Characteristic.Unfold.double := by
  apply Finsupp.lhom_ext
  intro a r
  rw [push_single,zeroQ,sign_zero,mul_one,double_single]
  rfl

theorem actualOddBaseDouble31 (L : Unary.Strict (oddWeights k I) (oddWeights k J))
    (P : Palette k I) (R : Palette k J) (x : A P) :
    up L P R (HigherReconstruction.Characteristic.Unfold.double x) =
      HigherReconstruction.Characteristic.Unfold.double (down L P R x) := by
  have h := base_square L P R x
  rw [actualOddPushDouble31,actualOddPushDouble31] at h
  exact h

#print axioms actualOddPushDouble31
#print axioms actualOddBaseDouble31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
