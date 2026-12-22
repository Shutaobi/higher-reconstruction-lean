import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfEmpty31
import HigherReconstruction.OddRoofDG

/-! Exact original differential block: the empty aerial Taylor of the
same actual CF construction is the actual suspended product in each
period parity. Its two original braces carry exactly the native δ sign. -/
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





open scoped BigOperators




open scoped BigOperators Classical


open HigherReconstruction.OddRoof.Taylor

def printedCFOriginalDifferentialExpr31 (js : List (Key I)) : PrintedCFOriginalExpr31 k I :=
  if js = [] then 0 else
    printedCFOriginalGenAtom31 k (.insert [] js) -
      koszulSign k (Grid.index js) • printedCFOriginalGenAtom31 k (.insert js [])

theorem printedCFOriginalDifferentialExpr_eval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (js : List (Key I)) :
    printedCFOriginalExprEval31 A o P d (printedCFOriginalDifferentialExpr31 js) =
      (if d then δ (dg₁ P) (Grid.index js) (printedCFOriginalGridTable31 A o P d js)
        else δ (dg₀ P) (Grid.index js) (printedCFOriginalGridTable31 A o P d js)) := by
  by_cases h : js=[]
  · subst js
    cases d
    · simp [printedCFOriginalDifferentialExpr31,printedCFOriginalGridTable_nil31]
    · simp [printedCFOriginalDifferentialExpr31,printedCFOriginalGridTable_nil31]
  · rw [printedCFOriginalDifferentialExpr31,if_neg h,map_sub,map_smul,
      printedCFOriginalGenAtom_eval31,printedCFOriginalGenAtom_eval31,
      printedCFOriginalGridTable_pos31 A o P d js h]
    cases d
    · change HigherReconstruction.OddRoof.Taylor.brace (wt false P.g) (TaylorAt A o P [])
          [(Grid.index js,TaylorAt A o P js)] -
        koszulSign k (Grid.index js) • HigherReconstruction.OddRoof.Taylor.brace (wt false P.g)
          (TaylorAt A o P js) [(Grid.index [],TaylorAt A o P [])] =
        δ (dg₀ P) (Grid.index js) (TaylorAt A o P js)
      rw [TaylorAt_empty,δ_eval,dg₀_m,HigherReconstruction.OddRoof.Taylor.differential,
        HigherReconstruction.OddRoof.Taylor.bracket,one_mul]
      rfl
    · change HigherReconstruction.OddRoof.Taylor.brace (wt true P.g) (printedCFActualTaylorHalf31 A o P [])
          [(Grid.index js,printedCFActualTaylorHalf31 A o P js)] -
        koszulSign k (Grid.index js) • HigherReconstruction.OddRoof.Taylor.brace (wt true P.g)
          (printedCFActualTaylorHalf31 A o P js) [(Grid.index [],printedCFActualTaylorHalf31 A o P [])] =
        δ (dg₁ P) (Grid.index js) (printedCFActualTaylorHalf31 A o P js)
      rw [printedCFActualTaylorHalfEmpty31,δ_eval,dg₁_m,HigherReconstruction.OddRoof.Taylor.differential,
        HigherReconstruction.OddRoof.Taylor.bracket,one_mul]
      rfl

#print axioms printedCFOriginalDifferentialExpr_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
