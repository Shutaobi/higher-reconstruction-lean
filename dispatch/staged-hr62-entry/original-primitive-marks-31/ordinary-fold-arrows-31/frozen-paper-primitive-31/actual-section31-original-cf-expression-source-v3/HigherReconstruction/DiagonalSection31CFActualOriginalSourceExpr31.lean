import HigherReconstruction.DiagonalSection31CFActualOriginalExpressions31
import HigherReconstruction.OddRoofGridTest

/-! The original finite SOURCE of the CF Taylor equation, written in
the same actual row generators. It uses the original pair coefficient,
lane and shuffle on the SAME original labels, in either period parity. -/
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

def printedCFOriginalGenAtom31 (k : Type) [Field k] {I : Type}
    (g : PrintedCFOriginalGen31 I) : PrintedCFOriginalExpr31 k I :=
  Finsupp.single g (1:k)

theorem printedCFOriginalGenAtom_eval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (g : PrintedCFOriginalGen31 I) :
    printedCFOriginalExprEval31 A o P d (printedCFOriginalGenAtom31 k g) =
      printedCFOriginalGenEval31 A o P d g := by
  rw [printedCFOriginalExprEval31,printedCFOriginalGenAtom31,Finsupp.linearCombination_single,one_smul]

def printedCFOriginalGridTable31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) : Grid.Table P :=
  fun js => if js = [] then 0 else printedCFActualTaylorParity31 A o P d js

theorem printedCFOriginalGridTable_nil31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) : printedCFOriginalGridTable31 A o P d [] = 0 :=
  if_pos rfl

theorem printedCFOriginalGridTable_pos31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (js : List (Key I)) (h : js ≠ []) :
    printedCFOriginalGridTable31 A o P d js = printedCFActualTaylorParity31 A o P d js :=
  if_neg h

theorem printedCFOriginalGridTable_even31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) :
    printedCFOriginalGridTable31 A o P false = (Cubic.selected A o P).map := by
  funext js
  by_cases h : js = []
  · subst js
    rw [printedCFOriginalGridTable_nil31,((Cubic.selected A o P).certified 0).nil]
  · rw [printedCFOriginalGridTable_pos31 A o P false js h]
    exact TaylorAt_positive A o P js h

variable {W n : ℕ}

def printedCFOriginalSourceBlockExpr31 (hw : 1 < W) (o : Labels I)
    (js ks : List (Key I)) : PrintedCFOriginalExpr31 k I :=
  match js with
  | [i,j] =>
    ∑ y ∈ Grid.lane I hw (Grid.deg i+Grid.deg j) (HigherReconstruction.OddRoof.DiscChart.Weight.wt W i+HigherReconstruction.OddRoof.DiscChart.Weight.wt W j),
      HigherReconstruction.OddRoof.DiscChart.Weight.entry y (Grid.pair o k i j) • printedCFOriginalGenAtom31 k (.row (y::ks))
  | _ => 0

theorem printedCFOriginalSourceBlockExpr_eval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (hw : 1 < W) (js ks : List (Key I)) :
    printedCFOriginalExprEval31 A o P d (printedCFOriginalSourceBlockExpr31 hw o js ks) =
      Grid.inside hw (printedCFOriginalGridTable31 A o P d) o js ks := by
  match js with
  | [] | [_] | _::_::_::_ => exact map_zero (printedCFOriginalExprEval31 A o P d)
  | [i,j] =>
    simp only [printedCFOriginalSourceBlockExpr31,Grid.inside,Grid.reducePair]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_smul,printedCFOriginalGenAtom_eval31,
      printedCFOriginalGridTable_pos31 A o P d (y::ks) (List.cons_ne_nil _ _)]
    rfl

def printedCFOriginalSourceExpr31 (hw : 1 < W) (o : Labels I)
    (j : Fin n → Key I) : PrintedCFOriginalExpr31 k I :=
  ∑ s : Finset (Fin n), koszul (fun i => Grid.atom k (j i)) s •
    printedCFOriginalSourceBlockExpr31 hw o (Grid.sublist j s) (Grid.sublist j sᶜ)

theorem printedCFOriginalSourceExpr_eval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (hw : 1 < W) (j : Fin n → Key I) :
    printedCFOriginalExprEval31 A o P d (printedCFOriginalSourceExpr31 hw o j) =
      Grid.RHS hw (printedCFOriginalGridTable31 A o P d) o j := by
  simp only [printedCFOriginalSourceExpr31,map_sum,map_smul,printedCFOriginalSourceBlockExpr_eval31,
    Grid.RHS]

#print axioms printedCFOriginalGenAtom_eval31
#print axioms printedCFOriginalGridTable_even31
#print axioms printedCFOriginalSourceBlockExpr_eval31
#print axioms printedCFOriginalSourceExpr_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
