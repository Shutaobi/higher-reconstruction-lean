import HigherReconstruction.HHBarCharMixed

/-!
# Coordinate powers are boundaries in genuine integer degree −1

The homotopy on exterior matrices is checked against the actual Laurent
weights. In particular an ungraded null-homotopy is not used as a proof
of null-homotopy in the integer-graded stabilization.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}

omit [DecidableEq I] in
theorem scalar_grade {r : Target k I} (hr : Mono 0 r) : wt 0 (scalar r : ordinary k I) := by
  rw [scalar,Algebra.algebraMap_eq_smul_one]
  have h : wt 0 (1 : ordinary k I) := (unitB (k:=k) (I:=I) 0).property
  exact degree.scalar hr h

omit [DecidableEq I] in
theorem pow_grade {X : ordinary k I} (h : wt 0 X) (n : ℕ) : wt 0 (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact (unitB (k:=k) (I:=I) 0).property
  | succ n ih => rw [pow_succ]; exact ih.mul h

omit [DecidableEq I] in
theorem telescope_grade {X Y z : ordinary k I} (hx : wt 0 X) (hy : wt 0 Y)
    (hz : wt (-1) z) (n : ℕ) : wt (-1) (Point.telescope X Y z n) := by
  induction n with
  | zero => rw [Point.telescope]; exact degree.zero _ _ _
  | succ n ih =>
    rw [Point.telescope]
    exact (hx.mul ih).add (hz.mul (pow_grade hy n))

theorem axis_grade (i : I) : wt (-1) (wedge (R:=Target k I) (e (P k I) i)) :=
  wedge_wt _ (basis_zero _ _)

namespace Cubic
variable {ι : J → I} (W : Cubic b ι)

theorem correction_grade (i : I) : wt 0 (Point.partialOp (e (P k I) i) W.op) := by
  rw [Point.partialOp,delta_apply]
  exact ((axis_grade i).mul W.degree).sub ((parity_wt 1 W.op W.degree).mul (axis_grade i))

theorem graded_power [CharZero k] [Fintype J] (t : Target k I) (ht : Mono 0 t)
    (i : I) (n : ℕ) (large : Fintype.card J < n*2) :
    ∃ z : (ordinaryK b).X (-1), delta (W.T t) z.val = scalar ((coord k i)^n) := by
  let x := e (P k I) i
  have hg : wt 0 (scalar (row k I x) : ordinary k I) := by
    rw [show row k I x = coord k i from row_axis i]
    exact scalar_grade (Mono.single _ _ (by decide))
  have hp : wt 0 (-(t • Point.partialOp x W.op)) :=
    (degree.scalar ht (W.correction_grade i)).neg
  refine ⟨⟨_,telescope_grade hg hp (axis_grade i) n⟩,?_⟩
  exact (Point.nullhomotopy (omitted k ι) (row k I) (column b) x
    (omitted_column ι W.skipped) two W.in_cube W.odd t n large).trans
      (congrArg (fun r => scalar (r^n)) (row_axis i))

theorem bound [CharZero k] [Fintype J] (t : Target k I) (ht : Mono 0 t)
    (i : I) : ∃ z : (ordinaryK b).X (-1), delta (W.T t) z.val =
      scalar ((coord k i)^(Fintype.card J/2+1)) :=
  W.graded_power t ht i _ (by omega)

#print axioms correction_grade
#print axioms graded_power
#print axioms bound
end Cubic
end HigherReconstruction.Characteristic.K
