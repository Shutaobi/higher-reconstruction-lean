import HigherReconstruction.DiagonalSection31ActualOddShiftDownstairs31

/-! Scalar semilinearity of the original odd strict unary on every
Laurent coefficient, including a negative simultaneous shift. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof (place place_single finiteLinear)
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))
variable (P : Palette k I) (R : Palette k J)

omit [CharZero k] in
theorem actualOddShiftPlace31 {T : Type*} (r n : ℤ) (x : Letters k T) :
    shift r (place n x) = place (n+r) x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,map_zero]
    exact (map_zero (place (k:=k) (T:=T) (n+r))).symm
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add]
  | single b c => rw [place_single,shift_single,place_single]

theorem actualOddShiftAll31 (r : ℤ) (x : A P) :
    up L P R (shift r x) = ((lambda L)^r).val • shift r (up L P R x) := by
  classical
  have h (a : P.S) (n : ℤ) :
      up L P R (shift r (Finsupp.single (a,n) 1)) =
        ((lambda L)^r).val • shift r (up L P R (Finsupp.single (a,n) 1)) := by
    rw [← place_single,actualOddShiftPlace31,actualOddShiftDownstairs31,
      actualOddShiftDownstairs31,map_smul,actualOddShiftPlace31,smul_smul,zpow_add]
    change (((lambda L)^n).val*((lambda L)^r).val) • _ =
      (((lambda L)^r).val*((lambda L)^n).val) • _
    rw [mul_comm]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add,smul_add]
  | single a s =>
    obtain ⟨a,n⟩ := a
    rw [show Finsupp.single (a,n) s = s • Finsupp.single (a,n) (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,h,map_smul,map_smul,smul_comm]

#print axioms actualOddShiftPlace31
#print axioms actualOddShiftAll31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
