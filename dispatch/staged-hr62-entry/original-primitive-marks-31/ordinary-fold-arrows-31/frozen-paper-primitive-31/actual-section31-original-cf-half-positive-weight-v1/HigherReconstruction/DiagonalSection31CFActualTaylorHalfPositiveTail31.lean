import HigherReconstruction.DiagonalSection31CFActualTaylorHalfPositiveNorm31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfPositiveFilter31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfFixed31

/-! The original positive half Taylor belongs to the actual sigma-fixed
tail. This is a filter and coefficient-space result, not a claim that
the full differential of the compactified graph is already integrated. -/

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

open HigherReconstruction.OddRoof.Taylor (mem_fixed)
open HigherReconstruction.OddRoof.Taylor.Prism (tail tail_iff)

theorem printedCFActualTaylorHalfPositiveTail31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : ℕ) (js : List (Key I)) (hjs : js ≠ []) :
    printedCFActualTaylorHalf31 A o P js ∈ tail P .fixed (W:ℤ) (Grid.depth W js) (Grid.index js) := by
  refine (tail_iff P).mpr ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact printedCFActualTaylorHalfPositiveNorm31 A o P js hjs
  · exact printedCFActualTaylorHalfArrayGrade31 A o P js
  · exact mem_fixed.mpr (printedCFActualTaylorHalfFixed31 A o P js)
  · exact printedCFActualTaylorHalfPositiveFilter31 A o P W js hjs

#print axioms printedCFActualTaylorHalfPositiveTail31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
