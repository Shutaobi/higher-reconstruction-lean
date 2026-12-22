import HigherReconstruction.DiagonalSection31CFActualTaylorColumnGrade31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31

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


theorem printedCFActualTaylorHalfAtGrade31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (w : List (E P)) (y : E P)
    (hy : printedCFActualTaylorHalf31 A o P js w (y.1,2*y.2+charge true w) ≠ 0) :
    wt true P.g (y.1,2*y.2+charge true w) =
      degree (wt true P.g) w + Grid.index js := by
  let a : Fin w.length → P.S := fun q => (w.get q).1
  have hpoly : printedCFActualTaylorColumn31 A o P js a y ≠ 0 := by
    intro h
    apply hy
    rw [printedCFActualTaylorHalf_at31]
    change koszulSign k (cross true P.g w) *
      MvPolynomial.eval (fun q : Fin w.length => ((w.get q).2:k)/2)
        (printedCFActualTaylorColumn31 A o P js a y) = 0
    rw [h,map_zero,mul_zero]
  have hg := printedCFActualTaylorColumnGrade31 A o P js a y hpoly
  have hw : List.ofFn a = w.map Prod.fst := by
    simpa only [a,List.map_ofFn,Function.comp_def] using
      congrArg (fun q : List (E P) => q.map Prod.fst) (List.ofFn_get w)
  rw [hw] at hg
  rw [degree_wt]
  simp only [wt,step,one_mul,origin]
  omega

#print axioms printedCFActualTaylorHalfAtGrade31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
