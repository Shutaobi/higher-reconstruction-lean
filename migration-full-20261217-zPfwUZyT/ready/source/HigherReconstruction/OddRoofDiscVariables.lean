import HigherReconstruction.OddRoofGraphComponents
import Mathlib.RingTheory.MvPowerSeries.Substitution
/-! Linear changes of variables in the actual formal power-series ring.
For a column i in the input space, D i j is its jth output coordinate.
The corresponding substitution sends Xⱼ to ∑ᵢ Dᵢⱼ Xᵢ. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap HigherReconstruction.Characteristic.Unfold
set_option maxHeartbeats 800000

namespace DiscChart
variable {k I J : Type*} [Field k]

open MvPowerSeries

def linVars [Fintype I] (D : I → J → k) (j : J) : MvPowerSeries I k :=
  ∑ i, D i j • MvPowerSeries.X i

theorem allowed [Fintype I] [Fintype J] (D : I → J → k) : HasSubst (linVars D) := by
  apply hasSubst_of_constantCoeff_zero
  intro j
  rw [linVars,map_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [Algebra.smul_def,map_mul,constantCoeff_X,mul_zero]

def pull [Fintype I] [Fintype J] (D : I → J → k) :
    MvPowerSeries J k →ₐ[k] MvPowerSeries I k :=
  substAlgHom (allowed D)

theorem pull_X [Fintype I] [Fintype J] (D : I → J → k) (j : J) :
    pull D (MvPowerSeries.X j) = linVars D j := substAlgHom_X _ _

theorem pull_C [Fintype I] [Fintype J] (D : I → J → k) (r : k) :
    pull D (MvPowerSeries.C r) = MvPowerSeries.C r := (pull D).commutes r

theorem linear_grade [Fintype I] [DecidableEq I] (D : I → J → k) (j : J) :
    (linVars D j).IsHomogeneous 1 := by
  apply isHomogeneous_iff_eq_homogeneousComponent.mpr
  apply MvPowerSeries.ext
  intro d
  rw [coeff_homogeneousComponent]
  split
  · rfl
  next h =>
    rw [linVars,map_sum]
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [map_smul,coeff_X,if_neg (fun e => h (by rw [e,Finsupp.degree_single])),smul_zero]

theorem constant_grade [DecidableEq I] : (1 : MvPowerSeries I k).IsHomogeneous 0 := by
  apply isHomogeneous_iff_eq_homogeneousComponent.mpr
  apply MvPowerSeries.ext
  intro d
  rw [coeff_homogeneousComponent]
  split
  · rfl
  next h => rw [coeff_one,if_neg (fun e => h (by rw [e,Finsupp.degree_zero]))]

theorem powers_grade [Fintype I] [DecidableEq I] (D : I → J → k) (j : J) (n : ℕ) :
    ((linVars D j)^n).IsHomogeneous n := by
  induction n with
  | zero => rw [pow_zero];exact constant_grade
  | succ n ih => rw [pow_succ];exact ih.mul (linear_grade D j)

theorem multi_grade [Fintype I] [DecidableEq I] (D : I → J → k) (d : J →₀ ℕ) :
    (d.prod fun j n => (linVars D j)^n).IsHomogeneous d.degree := by
  classical
  suffices h : ∀ s : Finset J, (∏ j ∈ s, (linVars D j)^(d j)).IsHomogeneous (∑ j ∈ s, d j)
    from fun {_} e => h d.support e
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty];exact constant_grade
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    exact IsHomogeneous.mul (powers_grade D j (d j)) ih

theorem homogeneous_pull [Fintype I] [Fintype J] (D : I → J → k)
    (f : MvPowerSeries J k) (n : ℕ) :
    homogeneousComponent n (pull D f) = pull D (homogeneousComponent n f) := by
  classical
  apply MvPowerSeries.ext
  intro e
  rw [coeff_homogeneousComponent,pull,substAlgHom_apply,substAlgHom_apply,
    coeff_subst (allowed D),coeff_subst (allowed D)]
  split
  next he =>
    refine finsum_congr ?_
    intro d
    rw [coeff_homogeneousComponent]
    split
    · rfl
    next h =>
      rw [IsHomogeneous.coeff_eq_zero (multi_grade D d) (show e.degree ≠ d.degree by omega),smul_zero,smul_zero]
  next he =>
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    rw [coeff_homogeneousComponent]
    split
    next h => rw [IsHomogeneous.coeff_eq_zero (multi_grade D d) (show e.degree ≠ d.degree by omega),smul_zero]
    · rw [zero_smul]

#print axioms allowed
#print axioms linear_grade
#print axioms multi_grade
#print axioms homogeneous_pull
end DiscChart
end HigherReconstruction.OddRoof
