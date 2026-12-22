import HigherReconstruction.DiagonalOrdinaryK
import HigherReconstruction.DiagonalOrdinaryPeriods
import HigherReconstruction.DiagonalExteriorOperators

/-!
# Ordinary left and right operators before and after the diagonal reduction
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
namespace Side

variable (t : Side)

abbrev push (k I : Type*) [Field k] [Fintype I] :
    ordinary k I →+* End (Coeff k I) I := changeRing I (liftCoeffs t)

theorem push_wt {n : ℤ} {x : ordinary k I} (h : wt n x) :
    wt n (t.push k I x) := by
  intro i j
  change Mono _ (coeffs (changeRing I (liftCoeffs t) x) i j)
  rw [change_coeffs]
  exact lift_homogeneous _ _ _ (h i j)

theorem red_push (x : ordinary k I) : red k I (t.push k I x) = x := by
  apply coeffs_ext
  intro i j
  rw [red,push,change_coeffs,change_coeffs,spec_lift]

variable (b : I → P k I)
theorem push_D : t.push k I (D b) =
    point (fun i => embedPotential (b i)) (axes t) (factor t 1) := by
  rw [push,D,change_factorization,point]
  have ha : (fun i : I => liftCoeffs t (AddMonoidAlgebra.single 0 (X i : P k I))) =
      (fun i => put (axes (k := k) t i)) := by
    funext i
    rw [lift_single,insert_X,factor_zero,mul_one]
    rfl
  have hb : (fun i : I => liftCoeffs t (AddMonoidAlgebra.single 1 (b i))) =
      vector (fun i => embedPotential (b i)) (axes t) (factor t 1) := by
    funext i
    rw [lift_single,vector,insert_apply]
    change _ = AddMonoidAlgebra.single (1 : ℤ) (1 : Coeff k I) *
       AddMonoidAlgebra.single 0 (factor t 1 * subst (axes t) (embedPotential (b i)))
    rw [AddMonoidAlgebra.single_mul_single,one_mul,add_zero,mul_comm]
  rw [ha,hb]

theorem first_D : first.push k I (D b) = point (fun i => embedPotential (b i)) z 1 := by
  rw [push_D]
  have ha : factor (k := k) (I := I) first 1 = 1 := by
    rw [factor,freq,zero_mul]
    exact map_one (MvPowerSeries.C : Periodic k →+* Coeff k I)
  rw [ha]
  rfl

theorem second_D :
    second.push k I (D b) = point (fun i => embedPotential (b i)) y ratio := by
  rw [push_D]
  have ha : factor (k := k) (I := I) second 1 = ratio := by
    rw [factor,freq,one_mul]
    rfl
  rw [ha]
  rfl

theorem red_first : red k I (point (fun i => embedPotential (b i)) z 1) = D b := by
  rw [← first_D,red_push]

theorem red_second : red k I (point (fun i => embedPotential (b i)) y ratio) = D b := by
  rw [← second_D,red_push]

#print axioms red_push
#print axioms first_D
#print axioms second_D
end Side

theorem embed_split {F : P k I} {b : I → P k I} (hb : Splits F b) :
    Splits (embedPotential F) (fun i => embedPotential (b i)) := by
  rw [Splits,← hb,embedPotential,map_sum]
  simp only [embedPotential,map_mul,map_X]

#print axioms embed_split
end
end HigherReconstruction.DiagonalOrdinary
