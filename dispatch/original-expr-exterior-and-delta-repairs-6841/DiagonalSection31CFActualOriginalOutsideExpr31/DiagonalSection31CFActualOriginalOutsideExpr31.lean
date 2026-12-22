import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31
import HigherReconstruction.OddRoofDR

/-! The original target outside block as an expression in the two
actual native single braces. Both empty positive-aerial rows are zero;
all original outside and bracket signs are retained. -/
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
open HigherReconstruction.OddRoof.Taylor.Prism (Side br dAt)

def printedCFOriginalSide31 : Bool → Side
  | false => .even
  | true => .odd

omit [CharZero k] in
private theorem printedCFNativeBraceZeroLeft31 {S : Type*} (g : S → ℤ)
    (q : ℤ) (f : Co k S) :
    HigherReconstruction.OddRoof.Taylor.brace g (0 : Co k S) [(q,f)] = 0 := by
  funext w
  simp [HigherReconstruction.OddRoof.Taylor.brace,aux,Finsupp.linearCombination_apply]

omit [CharZero k] in
private theorem printedCFNativeBraceZeroRight31 {S : Type*} (g : S → ℤ)
    (q : ℤ) (f : Co k S) :
    HigherReconstruction.OddRoof.Taylor.brace g f [(q,(0 : Co k S))] = 0 := by
  funext w
  simp [HigherReconstruction.OddRoof.Taylor.brace,aux]

def printedCFOriginalGridOutside31 (P : Palette k I) (d : Bool)
    (R : Grid.Table P) (js ks : List (Key I)) : Arrays P :=
  HigherReconstruction.OddRoof.DiscChart.Weight.χ k (Grid.index js-1) •
    br P (printedCFOriginalSide31 d) (Grid.index js) (Grid.index ks) (R js) (R ks)

def printedCFOriginalOutsideExpr31 (js ks : List (Key I)) : PrintedCFOriginalExpr31 k I :=
  if js = [] ∨ ks = [] then 0 else
    HigherReconstruction.OddRoof.DiscChart.Weight.χ k (Grid.index js-1) •
      (printedCFOriginalGenAtom31 k (.insert js ks) -
        koszulSign k (Grid.index js*Grid.index ks) • printedCFOriginalGenAtom31 k (.insert ks js))

theorem printedCFOriginalOutsideExpr_eval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (js ks : List (Key I)) :
    printedCFOriginalExprEval31 A o P d (printedCFOriginalOutsideExpr31 js ks) =
      printedCFOriginalGridOutside31 P d (printedCFOriginalGridTable31 A o P d) js ks := by
  by_cases h : js=[] ∨ ks=[]
  · rw [printedCFOriginalOutsideExpr31,if_pos h,map_zero]
    rcases h with h | h
    · subst js
      simp only [printedCFOriginalGridOutside31,printedCFOriginalGridTable_nil31,
        HigherReconstruction.OddRoof.Taylor.Prism.br,HigherReconstruction.OddRoof.Taylor.bracket,
        printedCFNativeBraceZeroLeft31,printedCFNativeBraceZeroRight31,smul_zero,sub_zero]
    · subst ks
      simp only [printedCFOriginalGridOutside31,printedCFOriginalGridTable_nil31,
        HigherReconstruction.OddRoof.Taylor.Prism.br,HigherReconstruction.OddRoof.Taylor.bracket,
        printedCFNativeBraceZeroLeft31,printedCFNativeBraceZeroRight31,smul_zero,sub_zero]
  · have hj : js ≠ [] := fun e => h (Or.inl e)
    have hk : ks ≠ [] := fun e => h (Or.inr e)
    rw [printedCFOriginalOutsideExpr31,if_neg h,map_smul,map_sub,map_smul,
      printedCFOriginalGenAtom_eval31,printedCFOriginalGenAtom_eval31,
      printedCFOriginalGridOutside31,printedCFOriginalGridTable_pos31 A o P d js hj,
      printedCFOriginalGridTable_pos31 A o P d ks hk]
    cases d <;> rfl

#print axioms printedCFOriginalOutsideExpr_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
