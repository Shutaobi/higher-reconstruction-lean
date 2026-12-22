import HigherReconstruction.HHBarCharPoint

/-!
# All four morphism differentials on the actual exterior modules

This is a construction of the ambient two-object category, including
the signed differential and its composition law. No quasi-isomorphism
of a smaller subcomplex is presumed.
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

structure Cubic (b : I → P k I) (ι : J → I) where
  skipped : ∀ j, b (ι j) = 0
  op : ordinary k I
  in_cube : op ∈ Point.E (omitted k ι) 3
  degree : wt 1 op

namespace Cubic
variable {ι : J → I} (W : Cubic b ι)

omit [DecidableEq I] in
theorem odd : parity W.op = -W.op := by
  rw [parity_twist 1 W.op W.degree,twist,if_neg (by decide)]

omit [DecidableEq I] in
theorem closed : delta (D b) W.op = 0 :=
  Point.omitted _ (omitted_column ι W.skipped) W.in_cube

def T (t : Target k I) : ordinary k I := D b + t • W.op

omit [DecidableEq I] in
theorem T_grade (t : Target k I) (ht : Mono 0 t) : wt 1 (W.T t) :=
  (D_degree b).add (degree.scalar ht W.degree)

omit [DecidableEq I] in
theorem T_odd (t : Target k I) : parity (W.T t) = -W.T t :=
  Point.twisted_odd _ _ (D_odd b) W.odd t

omit [DecidableEq I] in
theorem T_square [CharZero k] (t : Target k I) :
    W.T t * W.T t = scalar (row k I (column b)) :=
  (Point.twisted_square (omitted k ι) two W.closed W.in_cube W.odd t).trans
    (factorization_square (row k I) (column b))

omit [DecidableEq I] in
theorem T_split [CharZero k] {F : P k I} (h : Splits F b) (t : Target k I) :
    W.T t * W.T t = scalar (AddMonoidAlgebra.single 1 F) :=
  (Point.twisted_square (omitted k ι) two W.closed W.in_cube W.odd t).trans (D_square b h)

omit [DecidableEq I] in
theorem differential (s t : Target k I) (x : ordinary k I) {n : ℤ} (hx : wt n x) :
    mixed (W.T t) (W.T s) x =
      delta (D b) x + (t • (W.op*x) - s • (twist n x*W.op)) := by
  rw [mixed_apply,T,T,delta_apply,parity_twist n x hx,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm]
  abel

omit [DecidableEq I] in
theorem central (t : Target k I) (x : ordinary k I) {n : ℤ} (hx : wt n x)
    (hc : W.op*x = twist n x * W.op) :
    mixed (W.T t) (W.T t) x = delta (D b) x := by
  rw [W.differential t t x hx,hc,sub_self,add_zero]

omit [DecidableEq I] in
theorem mixed_sq [CharZero k] (s t : Target k I) (x : ordinary k I) :
    mixed (W.T t) (W.T s) (mixed (W.T t) (W.T s) x) = 0 := by
  rw [mixed_square _ _ _ _ (W.T_odd t) (W.T_odd s) (W.T_square t) (W.T_square s),sub_self,zero_smul]

omit [DecidableEq I] in
theorem leibniz (s t u : Target k I) (x y : ordinary k I) :
    mixed (W.T u) (W.T s) (x*y) =
      mixed (W.T u) (W.T t) x * y + parity x * mixed (W.T t) (W.T s) y := by
  simp only [mixed_apply,map_mul,sub_mul,mul_sub,mul_assoc]
  abel

theorem on_wedge (t : Target k I) (i : I) :
    delta (W.T t) (wedge (R:=Target k I) (e (P k I) i)) =
      scalar (coord k i) + t • Point.partialOp (e (P k I) i) W.op := by
  rw [T,D_eq,Point.coordinate _ _ _ W.odd,row_axis]

theorem on_old (t : Target k I) (i : I) (h : ∀ j, ι j ≠ i) :
    delta (W.T t) (wedge (R:=Target k I) (e (P k I) i)) = scalar (coord k i) := by
  rw [W.on_wedge,Point.partial_zero (omitted k ι) _ _ W.in_cube,smul_zero,add_zero]
  intro j
  exact Pi.single_eq_of_ne (h j) _

#print axioms T_split
#print axioms mixed_sq
#print axioms differential
#print axioms leibniz
#print axioms on_wedge
end Cubic
end HigherReconstruction.Characteristic.K
