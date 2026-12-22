import HigherReconstruction.DiagonalFibreMatrix
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

theorem neg (x : (Maps U V).X n) : read (-x) = -read x := by
  ext i j
  rw [value,Submodule.coe_neg,LinearMap.neg_apply,map_neg,Finsupp.neg_apply,map_neg]
  rfl

theorem sign (i : ℤ) (x : (Maps U V).X n) : read (twist i x) = twist i (read x) := by
  unfold twist
  split
  · rfl
  · exact neg x

theorem hom_formula (x : (Maps U V).X n) :
    (Maps U V).d n x =
      product (show 1+n=n+1 by omega) x (differential V) -
        twist n (product rfl (differential U) x) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  rw [hom_apply]
  unfold twist
  split <;> rfl

theorem at_d (x : (Maps U V).X n) :
    read ((Maps U V).d n x) =
      read (differential V) * read x - twist n (read x * read (differential U)) := by
  rw [hom_formula,sub,sign,mul,mul]

theorem on_minus_one (x : (Maps U V).X (-1)) :
    read ((Maps U V).d (-1) x) =
      read (differential V) * read x + read x * read (differential U) := by
  rw [at_d,twist,if_neg (by decide),sub_neg_eq_add]

#print axioms hom_formula
#print axioms at_d
#print axioms on_minus_one
end HigherReconstruction.PointRecovery.Fibre
end
