import HigherReconstruction.DiagonalSection31CFActualFixedGridRawAtomRead31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridTail31
import HigherReconstruction.DiagonalSection31CFActualOddMixedTaylorEquation31

/-! Apply the actual named-even-A.5 continuation to the original odd
quadrature on positive native keys. Density to general positive
power-series inputs is a separate result. -/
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
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators


theorem printedCFOriginalOddGridOnAtoms31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W n : ℕ} (hW : 1 < W)
    (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (j : Fin n → Key I) (hj : ∀ i, 1 ≤ HigherReconstruction.OddRoof.DiscChart.Weight.wt W (j i)) :
    Grid.fixedRaw31 hW (printedCFOriginalGridTable31 A o P true) o (fun i => Grid.atom k (j i)) = 0 := by
  rw [Grid.fixedRawAtomRead31 hW (printedCFOriginalOddGridGuard31 A o P W) o j hj,
    printedCFActualOddMixedTaylorEquation31 A o P hW h j,sub_self]

#print axioms printedCFOriginalOddGridOnAtoms31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
