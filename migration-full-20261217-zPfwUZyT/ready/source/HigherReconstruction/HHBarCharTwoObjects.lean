import HigherReconstruction.HHBarCharInteger

/-!
# Actual two-object dg source in the integer-graded factorization category

False is the original object; true the perturbed one. This exposes
multiplication, units, signed Leibniz rule and the degree-zero coordinate
boundary in the perturbed endomorphism complex.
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

namespace Cubic
open DiagonalTensor DiagonalRight

variable {ι : J → I} (W : Cubic b ι) [CharZero k]
    (t : Target k I) (ht : Mono 0 t)

def atObj (t : Target k I) (i : Bool) : Target k I := if i then t else 0

omit [CharZero k] [DecidableEq I] [Fintype I] in
include ht in
theorem atObj_grade (i : Bool) : Mono 0 (atObj t i) := by
  cases i
  · exact Mono.zero _
  · exact ht

def rowsHom (i j : Bool) : Cochain.{max u v,max u v} (P k I) where
  X n := rows k I n
  d n := LinearMap.codRestrict (rows k I (n+1))
    (((mixed (W.T (atObj t j)) (W.T (atObj t i))).restrictScalars (P k I)).comp
      (rows k I n).subtype) fun x =>
        mixed_wt _ _ (W.T_grade _ (atObj_grade t ht j)) (W.T_grade _ (atObj_grade t ht i))
          n x.val x.property
  dd _ x := Subtype.ext (W.mixed_sq _ _ x.val)

abbrev arrows (i j : Bool) := forget (MvPowerSeries.C : k →+* P k I) (W.rowsHom t ht i j)

def category : Source.{u,max u v,0} k where
  Obj := Bool
  arrows := W.arrows t ht
  unit _ := unitB b
  mul _ _ x y := ordinaryMul b rfl x y

omit [DecidableEq I] in
theorem category_d (i j : Bool) (n : ℤ) (x : (ordinaryK b).X n) :
    ((W.arrows t ht i j).d n x).val = delta (D b) x.val +
      ((atObj t j) • (W.op*x.val) - (atObj t i) • (twist n x.val * W.op)) :=
  W.differential _ _ _ x.property

omit [DecidableEq I] in
theorem trivial_d (n : ℤ) (x : (ordinaryK b).X n) :
    (W.arrows t ht false false).d n x = (ordinaryK b).d n x := by
  apply Subtype.ext
  rw [W.category_d]
  simp only [atObj,Bool.false_eq_true,if_false,zero_smul,sub_zero,add_zero]
  rfl

omit [DecidableEq I] in
theorem category_leibniz (i j l : Bool) {p q n : ℤ} (e : p+q=n)
    (x : (ordinaryK b).X p) (y : (ordinaryK b).X q) :
    (W.arrows t ht i l).d n (ordinaryMul b e x y) =
    ordinaryMul b (show p+1+q=n+1 by omega) ((W.arrows t ht j l).d p x) y +
    twist p (ordinaryMul b (show p+(q+1)=n+1 by omega) x ((W.arrows t ht i j).d q y)) := by
  apply Subtype.ext
  change mixed (W.T (atObj t l)) (W.T (atObj t i)) (x.val * y.val) = _
  rw [W.leibniz _ (atObj t j),parity_twist p x.val x.property]
  unfold twist
  split
  · rfl
  · simp only [Point.negmul]
    rfl

omit [DecidableEq I] in
theorem unit_closed (i : Bool) :
    (W.arrows t ht i i).d 0 (unitB b) = 0 := by
  apply Subtype.ext
  change delta (W.T (atObj t i)) 1 = 0
  rw [delta_apply,map_one,one_mul,mul_one,sub_self]

theorem true_power [Fintype J] (i : I) :
    ∃ z : (W.arrows t ht true true).X (-1), ((W.arrows t ht true true).d (-1) z).val =
      scalar ((coord k i)^(Fintype.card J/2+1)) := W.bound t ht i

#print axioms category
#print axioms category_d
#print axioms category_leibniz
#print axioms unit_closed
#print axioms true_power
end Cubic
end HigherReconstruction.Characteristic.K
