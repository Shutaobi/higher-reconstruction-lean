import HigherReconstruction.HHAngularCFDirected
import HigherReconstruction.OddRoofPowerOrdinary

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

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.BarCoderivation
variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

open Grid.Sym.Power
open Grid.Sym.Power.Slice

/-- The ordinary-polynomial sector of the signed-invariant coalgebra identity.
The period derivative is logarithmic; this suffices on nonnegative powers.
There is no filtration cutoff and no choice of a table or of a Taylor map. -/
def OperatorA5 : Prop :=
  ∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
    (∀ x ∈ w, 0 ≤ x.2) → targetSum (directed A o P) n z w = ordinary (directed A o P) o n z w

theorem operator_iff :
    OperatorA5 A o P ↔ A5 A o P := by
  have hw : 1 < (2:ℕ) := by decide
  rw [OperatorA5, ← Grid.Sym.Power.Slice.polynomial_iff hw, Configuration.polynomial_iff,
    ← sym_eq A o P]
  constructor
  · intro h n j hj w hw'
    rw [Motion.source_eq hw]
    exact h j hj w hw'
  · exact (Cubic.selected A o P).stokes hw

/-- Finite tensors of arbitrary integer Laurent exponents and arbitrary
Laurent ground inputs; this says nothing yet about an infinite sum over n. -/
theorem OperatorA5.laurent (h : OperatorA5 A o P) (z : Inv k I n) :
    targetSum (directed A o P) n z = ordinary (directed A o P) o n z := by
  have hw : 1 < (2:ℕ) := by decide
  have t : (Cubic.selected A o P).PolynomialIdentity := (Configuration.polynomial_iff A o P).mp ((operator_iff A o P).mp h)
  funext w
  refine (word_iff hw _ _ (fun _ => True) n w).mp ?_ z (by intro X hX i; trivial)
  intro j _
  rw [← sym_eq A o P, ← Motion.source_eq hw]
  exact congrFun ((Cubic.selected A o P).all_laurent t j) w

#print axioms operator_iff
#print axioms OperatorA5.laurent
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
