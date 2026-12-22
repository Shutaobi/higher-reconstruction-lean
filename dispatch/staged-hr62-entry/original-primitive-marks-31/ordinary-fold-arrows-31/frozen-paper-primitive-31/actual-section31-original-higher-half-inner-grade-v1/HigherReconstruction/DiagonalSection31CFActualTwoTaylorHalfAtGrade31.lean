import HigherReconstruction.DiagonalSection31CFActualTwoTaylorColumnGrade31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorHalfRead31

/-! An actual nonzero internal output of the higher half Taylor carries
the exact same suspended degree needed in the one-slot crossing theorem.
The odd coefficient's grade is derived, not supplied as a separate datum. -/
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


theorem printedCFTwoTaylorHalfAtGrade31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) (w : List (E P)) (y : E P)
    (hy : printedCFTwoTaylorHalf31 A o P i j w (y.1,2*y.2+charge true w) ≠ 0) :
    wt true P.g (y.1,2*y.2+charge true w) =
      degree (wt true P.g) w + Grid.index [i,j] := by
  let a : Fin w.length → P.S := fun q => (w.get q).1
  have hpoly : printedCFTwoTaylorColumn31 A o P i j a y ≠ 0 := by
    intro h
    apply hy
    rw [printedCFTwoTaylorHalf_at31]
    change koszulSign k (cross true P.g w) *
      MvPolynomial.eval (fun q : Fin w.length => ((w.get q).2:k)/2)
        (printedCFTwoTaylorColumn31 A o P i j a y) = 0
    rw [h,map_zero,mul_zero]
  have hg := printedCFTwoTaylorColumnGrade31 A o P i j a y hpoly
  have hw : List.ofFn a = w.map Prod.fst := by
    simpa only [a,List.map_ofFn,Function.comp_def] using
      congrArg (fun q : List (E P) => q.map Prod.fst) (List.ofFn_get w)
  rw [hw] at hg
  rw [degree_wt]
  change P.g y.1 + (2*y.2+charge true w) =
    degree P.g (w.map Prod.fst) + charge true w + Grid.index [i,j]
  omega

#print axioms printedCFTwoTaylorHalfAtGrade31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
