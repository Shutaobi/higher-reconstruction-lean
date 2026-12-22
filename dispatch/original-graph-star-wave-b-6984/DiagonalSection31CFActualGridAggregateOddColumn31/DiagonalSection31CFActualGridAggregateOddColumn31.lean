import HigherReconstruction.DiagonalSection31CFActualGridAggregateEvenColumn31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31

/-! The same aggregate polynomial, at the actual native odd half
periods, reads the coefficient on the same finite source band. There
is one common whole-word crossing, not one new sign per aerial row. -/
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
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open scoped Classical

theorem printedCFAggregateTaylorOddAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (B : Finset (Key I)) (x : HigherReconstruction.ContactFormal.Series.Poly k I) (m : ℕ)
    (w : List (E P)) (y : E P) :
    Grid.quad B x (m+1) (fun js =>
      printedCFOriginalGridTable31 A o P true js w (y.1,2*y.2+charge true w)) =
      koszulSign k (cross true P.g w) * MvPolynomial.eval (fun i : Fin w.length => ((w.get i).2:k)/2)
        (printedCFAggregateTaylorColumn31 A o P B x m (fun i => (w.get i).1) y) := by
  let s := koszulSign k (cross true P.g w)
  let u : Fin w.length → k := fun i => ((w.get i).2:k)/2
  let L : MvPolynomial (Fin w.length) k →ₗ[k] k := s • (MvPolynomial.aeval u).toLinearMap
  change _ = L (Grid.quad B x (m+1)
    (fun js => printedCFActualTaylorColumn31 A o P js (fun i => (w.get i).1) y))
  rw [← Grid.quad_map]
  apply Grid.quad_congr
  intro js hj _
  have hjs : js ≠ [] := by
    intro h
    rw [h,List.length_nil] at hj
    omega
  rw [printedCFOriginalGridTable_pos31 A o P true js hjs]
  exact printedCFActualTaylorHalf_at31 A o P js w y

#print axioms printedCFAggregateTaylorOddAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion

