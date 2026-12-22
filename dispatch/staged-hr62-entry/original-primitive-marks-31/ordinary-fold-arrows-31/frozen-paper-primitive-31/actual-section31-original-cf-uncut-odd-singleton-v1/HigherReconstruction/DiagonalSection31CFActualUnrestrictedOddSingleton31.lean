import HigherReconstruction.DiagonalSection31CFActualTaylorSingletonSlice31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfPositiveTail31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfRestrict31
import HigherReconstruction.DiagonalSection31CFActualOriginalExprEvenImpliesOdd31
import HigherReconstruction.DiagonalSection31CFActualOriginalDifferentialExpr31
import HigherReconstruction.DiagonalNormalSingleton

/-! The actual half-period first CF atom, for every signed coefficient
key, is a closed normalized odd cochain and restricts to the checked
original E₀ singleton. Unary closedness uses its even HKR comparison,
not the positive-tail A.5 defect or a weight hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped BigOperators

theorem printedCFActualGridEvenAtSingleton31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (j : Key I) :
    printedCFOriginalGridTable31 A o P false [j] = Cut.singleton P o j := by
  rw [printedCFOriginalGridTable_pos31 A o P false [j] (List.cons_ne_nil _ _)]
  change TaylorAt A o P [j] = _
  rw [TaylorAt_positive A o P [j] (List.cons_ne_nil _ _)]
  change Grid.Sym.average ((Cubic.selected A o P).program.table o) [j] = _
  rw [Grid.Sym.single]
  rfl

theorem printedCFActualGridOddAtSingleton31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (j : Key I) :
    restrict P (printedCFOriginalGridTable31 A o P true [j]) = Cut.singleton P o j := by
  rw [printedCFOriginalGridTable_pos31 A o P true [j] (List.cons_ne_nil _ _)]
  change restrict P (printedCFActualTaylorHalf31 A o P [j]) = _
  rw [printedCFActualTaylorHalfRestrict31]
  rw [← printedCFActualGridEvenAtSingleton31 A o P j,
    printedCFOriginalGridTable_pos31 A o P false [j] (List.cons_ne_nil _ _)]
  rfl

theorem printedCFActualGridOddSingletonMem31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (j : Key I) :
    printedCFOriginalGridTable31 A o P true [j] ∈ plusC P (Grid.deg j) := by
  rw [printedCFOriginalGridTable_pos31 A o P true [j] (List.cons_ne_nil _ _)]
  change printedCFActualTaylorHalf31 A o P [j] ∈ plusC P (Grid.deg j)
  have h := printedCFActualTaylorHalfPositiveTail31 A o P 2 [j] (List.cons_ne_nil _ _)
  have hi : Grid.index [j] = Grid.deg j := by
    simp only [Grid.index,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      sub_add_cancel]
  rw [hi] at h
  exact h.1

theorem printedCFActualGridOddSingletonClosed31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (j : Key I) :
    dAt P .odd (Grid.deg j) (printedCFOriginalGridTable31 A o P true [j]) = 0 := by
  let F := printedCFOriginalDifferentialExpr31 (k:=k) [j]
  have hi : Grid.index [j] = Grid.deg j := by
    simp only [Grid.index,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      sub_add_cancel]
  have he : printedCFOriginalExprEval31 A o P false F =
      printedCFOriginalExprEval31 A o P false 0 := by
    change printedCFOriginalExprEval31 A o P false (printedCFOriginalDifferentialExpr31 [j]) = _
    rw [printedCFOriginalDifferentialExpr_eval31,map_zero]
    change δ (dg₀ P) (Grid.index [j]) (printedCFOriginalGridTable31 A o P false [j]) = 0
    rw [hi,printedCFActualGridEvenAtSingleton31 A o P j]
    exact Cut.singleton_closed P o j
  have ho := printedCFOriginalExprEvenImpliesOdd31 A o P F 0 he
  change printedCFOriginalExprEval31 A o P true (printedCFOriginalDifferentialExpr31 [j]) =
     printedCFOriginalExprEval31 A o P true 0 at ho
  rw [printedCFOriginalDifferentialExpr_eval31,map_zero] at ho
  change δ (dg₁ P) (Grid.index [j]) (printedCFOriginalGridTable31 A o P true [j]) = 0 at ho
  rw [hi] at ho
  exact ho

#print axioms printedCFActualGridEvenAtSingleton31
#print axioms printedCFActualGridOddAtSingleton31
#print axioms printedCFActualGridOddSingletonMem31
#print axioms printedCFActualGridOddSingletonClosed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
