import HigherReconstruction.DiagonalAngularStarDouble
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof

omit [CharZero k] [DecidableEq I] [Fintype I] in
theorem deriv_shift (i : I) (r : ℤ) (x : Exterior k I) :
    D k i (period k r • x) = period k r • D k i x :=
  (Graph.diff k i).map_smul _ _

omit [CharZero k] [DecidableEq I] [Fintype I] in
theorem invol_shift (r : ℤ) (x : Exterior k I) :
    grade (period k r • x) = period k r • grade x :=
  by
    change KoszulWick.sign (period k r • x) = period k r • KoszulWick.sign x
    rw [map_smul]

omit [CharZero k] [Fintype I] in
theorem invol_theta (i : I) : grade (theta k i) = -(theta k i) := by
  change KoszulWick.sign (theta k i) = _
  rw [theta,CliffordAlgebra.involute_ι]

omit [CharZero k] [Fintype I] in
theorem invol_two (i j : I) : grade (theta k i * theta k j) = theta k i * theta k j := by
  change KoszulWick.sign (theta k i * theta k j) = _
  rw [map_mul]
  change grade _ * grade _ = _
  rw [invol_theta,invol_theta,neg_mul_neg]

theorem dtheta (i j : I) : D k i (theta k j) = if i = j then 1 else 0 := by
  simpa only [mul_one,D_one,mul_zero,sub_zero] using D_cons (k:=k) i j 1

theorem dgrade_odd (i : I) (a : ℤ) :
    D k i (grade (period k a • theta k i)) = -(period k a • (1:Exterior k I)) := by
  rw [invol_shift,invol_theta,smul_neg,map_neg,deriv_shift,dtheta,if_pos rfl]

theorem dgrade_even (i j : I) (h : i ≠ j) (a : ℤ) :
    D k i (grade (period k a • (theta k i * theta k j))) = period k a • theta k j := by
  rw [invol_shift,invol_two,deriv_shift,D_cons,dtheta,if_neg h,if_pos rfl,mul_zero,sub_zero]

theorem Euler_constant (b : ℤ) :
    euler B (period k b • (1:Exterior k I)) = (b:k) • period k b • (1:Exterior k I) := by
  have h := euler_basis B (B.u,b)
  rw [B.basic_eq] at h
  exact h

theorem right_constant (i : I) (r b : ℤ) (x : Exterior k I) :
    readTwo B (Cut.singleton B o (mixedKey i r)) x (period k b • (1:Exterior k I)) =
      -(period k (r+b) • (2:k)⁻¹ • (b:k) • D k i (grade x)) := by
  rw [mixed_value,Euler_constant,deriv_shift,D_one,smul_zero,mul_zero,add_zero,
      mul_smul_comm (b:k),mul_smul_comm (period k b),mul_one,
      smul_neg,smul_neg,smul_neg,smul_neg,smul_comm (b:k) (period k b),
      smul_comm ((2:k)⁻¹) (period k b),← mul_smul (period k r),periods]

theorem left_constant (i : I) (r b : ℤ) (x : Exterior k I) :
    readTwo B (Cut.singleton B o (mixedKey i r)) (period k b • (1:Exterior k I)) x =
      period k (r+b) • (2:k)⁻¹ • (b:k) • D k i x := by
  have hg : grade (1:Exterior k I) = 1 := grade_one
  rw [mixed_value,Euler_constant,invol_shift,hg,deriv_shift,D_one,smul_zero,neg_zero,
    zero_mul,zero_add,smul_mul_assoc (b:k),smul_mul_assoc (period k b),one_mul,
    smul_comm (b:k) (period k b),smul_comm ((2:k)⁻¹) (period k b),
    ← mul_smul (period k r),periods]

#print axioms invol_two
#print axioms dgrade_odd
#print axioms dgrade_even
#print axioms right_constant
#print axioms left_constant

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

