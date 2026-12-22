import HigherReconstruction.HHAngularCFApplication

/-! The original saturated even Taylor list has the existing tail
estimate on positive aerial arity. The empty list denotes multiplication
and is not silently asserted to be normalized. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators

open HigherReconstruction.OddRoof.Taylor.Prism (tail)

theorem printedCFActualTaylorPositiveEvenTail31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : ℕ) (js : List (Key I)) (hjs : js ≠ []) :
    TaylorAt A o P js ∈ tail P .even (W:ℤ) (Grid.depth W js) (Grid.index js) := by
  rw [taylor_eq,Stokes.augment,if_neg hjs]
  exact top_tail A o P W js

#print axioms printedCFActualTaylorPositiveEvenTail31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
