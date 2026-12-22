import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedBracePolynomial31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31

/-! Finite linear expressions in the actual CF Taylor rows and their
single native insertions.  These are syntax for the SAME cochains and
the SAME signed polynomial reads, not an extra analytic input. -/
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



inductive PrintedCFOriginalGen31 (I : Type) where
  | row (js : List (Key I))
  | insert (js ks : List (Key I))

abbrev PrintedCFOriginalExpr31 (k I : Type) [Field k] := PrintedCFOriginalGen31 I →₀ k

def printedCFActualTaylorParity31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) (js : List (Key I)) : Arrays P :=
  match d with
  | false => TaylorAt A o P js
  | true => printedCFActualTaylorHalf31 A o P js

def printedCFOriginalGenEval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) : PrintedCFOriginalGen31 I → Arrays P
  | .row js => printedCFActualTaylorParity31 A o P d js
  | .insert js ks => HigherReconstruction.OddRoof.Taylor.brace (wt d P.g)
      (printedCFActualTaylorParity31 A o P d js)
      [(Grid.index ks,printedCFActualTaylorParity31 A o P d ks)]

def printedCFOriginalExprEval31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d : Bool) : PrintedCFOriginalExpr31 k I →ₗ[k] Arrays P :=
  Finsupp.linearCombination k (printedCFOriginalGenEval31 A o P d)

def printedCFOriginalGenPolynomial31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : List (Track J (E P))) (v : P.S) (t : ℤ) :
    PrintedCFOriginalGen31 I → MvPolynomial J k
  | .row js => printedCFActualTaylorTrackedSymbol31 A o P js W (v,t)
  | .insert js ks => printedCFActualTaylorTrackedBracePolynomial31 A o P js ks W v t

def printedCFOriginalExprPolynomial31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : List (Track J (E P))) (v : P.S) (t : ℤ) :
    PrintedCFOriginalExpr31 k I →ₗ[k] MvPolynomial J k :=
  Finsupp.linearCombination k (printedCFOriginalGenPolynomial31 A o P W v t)

#print axioms printedCFOriginalExprEval31
#print axioms printedCFOriginalExprPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
