import HigherReconstruction.DiagonalSection31CFActualTwoTaylorFixedSymbol31
import HigherReconstruction.DiagonalSection31CFFirstHalfColumnRead31

/-! One literal higher odd Taylor component, on the native odd word
basis. The same unique finite column, chosen by the actual EVEN
two-aerial Taylor map on that fixed exterior word, is evaluated at
the HALF exponents and the original suspended crossing is attached
once. This construction does not assert that it satisfies a mixed
Taylor equation. -/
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


def printedCFTwoTaylorHalf31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) : Arrays P :=
  fun w => printedCFFirstHalfColumn31 P w.get
    (printedCFTwoTaylorColumn31 A o P i j (fun a => (w.get a).1))

theorem printedCFTwoTaylorHalf_at31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) (w : List (E P)) (y : E P) :
    printedCFTwoTaylorHalf31 A o P i j w (y.1,2*y.2+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval (fun a : Fin w.length => ((w.get a).2:k)/2)
          (printedCFTwoTaylorColumn31 A o P i j (fun a => (w.get a).1) y) := by
  simpa only [printedCFTwoTaylorHalf31,List.ofFn_get] using
    printedCFFirstHalfColumn_at31 P w.get
      (printedCFTwoTaylorColumn31 A o P i j (fun a => (w.get a).1)) y

#print axioms printedCFTwoTaylorHalf_at31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
