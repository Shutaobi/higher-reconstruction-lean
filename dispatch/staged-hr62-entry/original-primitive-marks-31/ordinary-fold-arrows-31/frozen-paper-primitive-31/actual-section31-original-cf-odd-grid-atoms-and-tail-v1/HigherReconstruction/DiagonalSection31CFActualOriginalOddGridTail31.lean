import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfPositiveTail31
import HigherReconstruction.DiagonalSection31CFActualFixedGridExtend31

/-! Apply the exact fixed tail proof to the actual odd table of the
original mixed equation. Its empty row is the original defective
table's zero, not the binary multiplication inserted into the defect. -/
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


open HigherReconstruction.OddRoof.Taylor.Prism (tail)

theorem printedCFOriginalOddGridGuard31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : ℕ) :
    Grid.FixedGuard31 W (printedCFOriginalGridTable31 A o P true) 0 0 := by
  intro js _
  simp only [add_zero]
  by_cases h : js = []
  · subst js
    rw [printedCFOriginalGridTable_nil31]
    exact Submodule.zero_mem _
  · rw [printedCFOriginalGridTable_pos31 A o P true js h]
    exact printedCFActualTaylorHalfPositiveTail31 A o P W js h

theorem printedCFOriginalOddGridExtendTail31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) {r : ℤ} {u : Word k I}
    (hu : Bound W r u) :
    Grid.extend hW (printedCFOriginalGridTable31 A o P true) u ∈
      tail P .fixed (W:ℤ) r (out u) :=
  Grid.fixedExtendGuard31 hW (printedCFOriginalOddGridGuard31 A o P W) hu

#print axioms printedCFOriginalOddGridGuard31
#print axioms printedCFOriginalOddGridExtendTail31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
