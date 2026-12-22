import HigherReconstruction.DiagonalSection31CFActualOriginalOutsideExpr31
import HigherReconstruction.DiagonalSection31CFActualOriginalDifferentialExpr31

/-! The actual target of original CF (7), in the same suspended
native conventions: true differential plus ONE HALF of the original
ordered shuffle sum of signed target brackets. The parity switch
changes only the actual native product and ground cochains. -/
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



open HigherReconstruction.OddRoof.Taylor.Prism (Side dAt)

variable {n : ℕ}

def printedCFOriginalGridLHS31 (P : Palette k I) (d : Bool)
    (R : Grid.Table P) (j : Fin n → Key I) : Arrays P :=
  dAt P (printedCFOriginalSide31 d) (Grid.index (List.ofFn j)) (R (List.ofFn j)) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul (fun i => Grid.atom k (j i)) s •
      printedCFOriginalGridOutside31 P d R (Grid.sublist j s) (Grid.sublist j sᶜ))

def printedCFOriginalTargetExpr31 (j : Fin n → Key I) : PrintedCFOriginalExpr31 k I :=
  printedCFOriginalDifferentialExpr31 (List.ofFn j) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul (fun i => Grid.atom k (j i)) s •
      printedCFOriginalOutsideExpr31 (Grid.sublist j s) (Grid.sublist j sᶜ))

theorem printedCFOriginalTargetExpr_eval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (j : Fin n → Key I) :
    printedCFOriginalExprEval31 A o P d (printedCFOriginalTargetExpr31 j) =
      printedCFOriginalGridLHS31 P d (printedCFOriginalGridTable31 A o P d) j := by
  have h : printedCFOriginalExprEval31 A o P d (printedCFOriginalDifferentialExpr31 (List.ofFn j)) =
      dAt P (printedCFOriginalSide31 d) (Grid.index (List.ofFn j))
        (printedCFOriginalGridTable31 A o P d (List.ofFn j)) := by
    cases d <;> exact printedCFOriginalDifferentialExpr_eval31 A o P _ (List.ofFn j)
  simp only [printedCFOriginalTargetExpr31,printedCFOriginalGridLHS31,map_add,map_smul,map_sum,
    h,printedCFOriginalOutsideExpr_eval31]

#print axioms printedCFOriginalTargetExpr_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
