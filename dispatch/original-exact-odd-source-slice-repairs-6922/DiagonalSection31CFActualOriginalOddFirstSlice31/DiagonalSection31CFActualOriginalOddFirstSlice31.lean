import HigherReconstruction.DiagonalSection31CFActualFixedFirstGridSlice31
import HigherReconstruction.DiagonalSection31CFActualTaylorSingletonSlice31
import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31

/-! Read the actual first odd CF extension separately on each pure
monomial slice of the completed source, not merely on bounded weight
tails or one representative. The input may be an infinite series. -/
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



open HigherReconstruction.OddRoof.Taylor.Prism (Slice)

theorem printedCFOriginalOddFirstSlice31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (p n a e : ℤ) (x : HigherReconstruction.ContactFormal.Series.Poly k I)
    (hx : Grid.FirstKeySlice31 n a e x) :
    Slice P true n a e (Grid.extend hW (printedCFOriginalGridTable31 A o P true) [(p,x)]) := by
  apply Grid.fixedFirstGridSlice31 hW _ p n a e x hx
  intro j
  rw [printedCFOriginalGridTable_pos31 A o P true [j] (List.cons_ne_nil _ _)]
  exact printedCFActualTaylorOddSingletonSlice31 A o P j

#print axioms printedCFOriginalOddFirstSlice31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
