import HigherReconstruction.OddRoofDiscVariables
import HigherReconstruction.OddRoofDiscInput
/-! Coordinate change on the Smith evaluation of an arbitrary finite-output
Taylor map. No bound on its arity is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap HigherReconstruction.Characteristic.Unfold
set_option maxHeartbeats 800000

namespace DiscChart
variable {k I J : Type*} [Field k]

open MvPowerSeries
variable {A : Type*} [Fintype I] [Fintype J]

theorem mono_expansion (D : I → J → k) {n : ℕ} (b : Fin n → J) (z : k) :
    pull D (monomial (Smith.ind b) z) =
      ∑ a : Fin n → I, monomial (Smith.ind a) ((∏ r, D (a r) (b r)) * z) := by
  classical
  rw [Smith.monomial_formula,map_mul,pull_C,map_prod]
  simp only [pull_X,linVars]
  rw [Fintype.prod_sum (fun r : Fin n => fun i : I => D i (b r) • (X i : MvPowerSeries I k)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [smul_eq_C_mul,Smith.monomial_formula]
  rw [Finset.prod_mul_distrib,← map_prod,← mul_assoc,← map_mul,mul_comm z]

theorem term_input (D : I → J → k) (m : List A → Letters k A) (θ : J → Letters k A)
    (z : A) (n : ℕ) :
    Smith.term m (mix D θ) z n = pull D (Smith.term m θ z n) := by
  rw [Smith.term,Smith.term,map_sum]
  simp only [mono_expansion,input_expansion,map_sum,map_smul,Finsupp.finset_sum_apply,
    Finsupp.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]

theorem disc_input (D : I → J → k) (m : List A → Letters k A) (θ : J → Letters k A)
    (z : A) :
    Smith.disc m (mix D θ) z = pull D (Smith.disc m θ z) := by
  classical
  apply MvPowerSeries.ext
  intro e
  have q : homogeneousComponent e.degree (Smith.disc m (mix D θ) z) =
      homogeneousComponent e.degree (pull D (Smith.disc m θ z)) := by
    rw [homogeneous_pull,Smith.component,Smith.component,term_input]
  simpa only [coeff_homogeneousComponent,if_pos rfl] using congrArg (coeff e) q

#print axioms mono_expansion
#print axioms term_input
#print axioms disc_input
end DiscChart
end HigherReconstruction.OddRoof
