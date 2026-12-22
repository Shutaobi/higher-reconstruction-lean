import HigherReconstruction.DiagonalSection31CFActualTaylorFixedSymbol31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorFixedSymbol31
import HigherReconstruction.DiagonalSection31CFFirstHalfColumnRead31

/-! The all-aerial-list canonical construction specializes to the same
two-aerial coefficient already verified, not to an alternate symbolic
model.  Half evaluation uses that one column at each exact ground word. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators
variable {n : ℕ}

theorem printedCFActualTaylorColumn_two_same31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) (a : Fin n → P.S) :
    printedCFActualTaylorColumn31 A o P [i,j] a = printedCFTwoTaylorColumn31 A o P i j a := by
  apply printedCFFirstFiniteColumn_unique31 P
  intro u
  have hl := printedCFActualTaylorColumn_even31 A o P [i,j] a u
  have hr := printedCFTwoTaylorColumn_even31 A o P i j a u
  have h := congrArg (shift (-(∑ p,u p)) (k:=k) (B:=P.S)) (hl.symm.trans hr)
  simpa only [shift_join,add_neg_cancel,shift_zero] using h

def printedCFActualTaylorHalf31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) : Arrays P :=
  fun w => printedCFFirstHalfColumn31 P w.get
    (printedCFActualTaylorColumn31 A o P js (fun p => (w.get p).1))

theorem printedCFActualTaylorHalf_at31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (w : List (E P)) (y : E P) :
    printedCFActualTaylorHalf31 A o P js w (y.1,2*y.2+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval (fun p : Fin w.length => ((w.get p).2:k)/2)
          (printedCFActualTaylorColumn31 A o P js (fun p => (w.get p).1) y) := by
  simpa only [printedCFActualTaylorHalf31,List.ofFn_get] using
    printedCFFirstHalfColumn_at31 P w.get
      (printedCFActualTaylorColumn31 A o P js (fun p => (w.get p).1)) y

#print axioms printedCFActualTaylorColumn_two_same31
#print axioms printedCFActualTaylorHalf_at31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
