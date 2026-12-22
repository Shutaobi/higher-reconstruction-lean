import HigherReconstruction.HHAngularCFScaleGrid

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration


namespace ChartScale
variable (t : kˣ)

variable (F : Grid.Table P) (o : Weight.Labels I) (w : List (E P))
open Grid Grid.Sym.Power Grid.Sym.Power.Slice

theorem extend_axis (f g : Inv k I n →ₗ[k] Arrays P) (a : k)
    (h : ∀ X : Fin n → Key I, f (polarized k X) w = a • g (polarized k X) w)
    (z : Inv k I n) : f z w = a • g z w := by
  rw [Grid.Sym.Power.Slice.expansion z,map_smul,map_smul,map_sum,map_sum]
  simp only [Pi.smul_apply,sum_apply,map_smul]
  rw [smul_comm a]
  congr 1
  rw [smul_sum]
  apply sum_congr rfl
  intro X _
  rw [h,smul_comm]

theorem scale_target (z : Inv k I n) :
    targetSum (rescale t F) n z w =
      boundary t n w.length • targetSum F n z w := by
  refine extend_axis w _ _ _ ?_ z
  intro X
  rw [← targetSum_at,← targetSum_at,average_scale,lhs_scale]

theorem scale_source (z : Inv k I n) :
    ordinary (rescale t F) o n z w =
      sourceFactor t n w.length • ordinary F o n z w := by
  refine extend_axis w _ _ _ ?_ z
  intro X
  have hw : 1 < (2 : ℕ) := by decide
  rw [← ordinary_at hw,← ordinary_at hw,average_scale,rhs_scale]

/-- The outer U on the RHS has one fewer form; the C₂ integral
which supplies the source bracket contributes the missing angle.
No invariance under rescaling only the U's is used here. -/
theorem circle_iff (z : Inv k I n) :
    targetSum (rescale t F) n z w = (t:k) • ordinary (rescale t F) o n z w ↔
      targetSum F n z w = ordinary F o n z w := by
  rw [scale_target,scale_source,← mul_smul,circle]
  exact (smul_right_injective _ (boundary_nonzero t n w.length)).eq_iff

theorem polynomial_rescale [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) :
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum (rescale t (directed A o P)) n z w =
        (t:k) • ordinary (rescale t (directed A o P)) o n z w) ↔ A5 A o P := by
  simp only [circle_iff]
  exact operator_iff A o P

#print axioms extend_axis
#print axioms scale_target
#print axioms scale_source
#print axioms circle_iff
#print axioms polynomial_rescale
end ChartScale
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
