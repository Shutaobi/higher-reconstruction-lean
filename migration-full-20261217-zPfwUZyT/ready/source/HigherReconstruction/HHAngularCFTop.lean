import HigherReconstruction.HHAngularCFScaleTop
import HigherReconstruction.DiagonalAngularFaceSingletonJoin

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

open Grid.Sym.Power Grid.Sym.Power.Slice

theorem port : StarPort A o P := by intro m j w; exact first_tensor A o P j w

theorem all_slots : directed A o P = top o P A.volumes := uniform A o P (port A o P)

theorem formula_nine :
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum (top o P A.volumes) n z w =
        ordinary (top o P A.volumes) o n z w) ↔ A5 A o P :=
  uniform_test A o P (port A o P)

theorem bare_formula :
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum (top o P (ChartScale.bare A)) n z w =
        A.scalar A.τ • ordinary (top o P (ChartScale.bare A)) o n z w) ↔ A5 A o P :=
  ChartScale.unscaled_iff A o P (port A o P)

#print axioms port
#print axioms all_slots
#print axioms formula_nine
#print axioms bare_formula
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
