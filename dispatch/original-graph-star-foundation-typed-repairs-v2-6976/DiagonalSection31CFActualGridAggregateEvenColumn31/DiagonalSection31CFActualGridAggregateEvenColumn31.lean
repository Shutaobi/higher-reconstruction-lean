import HigherReconstruction.DiagonalSection31CFActualTaylorEvenAt31
import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31
import HigherReconstruction.OddRoofGridStencil

/-! One true fixed finite source band defines a shared polynomial
column by the original signed Laurent quadrature. Evaluating it on
the integer grid and restoring the common period gives the original
even chart value. No fictitious aerial or grade slices are introduced. -/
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

def printedCFAggregateTaylorColumn31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (B : Finset (Key I)) (x : HigherReconstruction.ContactFormal.Series.Poly k I) (m : ℕ)
    {n : ℕ} (a : Fin n → P.S) (y : E P) : MvPolynomial (Fin n) k :=
  Grid.quad B x (m+1) (fun js => printedCFActualTaylorColumn31 A o P js a y)

theorem printedCFAggregateTaylorEvenAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (B : Finset (Key I)) (x : HigherReconstruction.ContactFormal.Series.Poly k I) (m : ℕ)
    {n : ℕ} (a : Fin n → P.S) (e : Fin n → ℤ) (y : E P) :
    Grid.quad B x (m+1) (fun js =>
      printedCFOriginalGridTable31 A o P false js (List.ofFn (fun i => (a i,e i)))
        (y.1,y.2+∑ i,e i)) =
      MvPolynomial.eval (fun i => (e i:k)) (printedCFAggregateTaylorColumn31 A o P B x m a y) := by
  let L : MvPolynomial (Fin n) k →ₗ[k] k := (MvPolynomial.aeval (fun i => (e i:k))).toLinearMap
  change _ = L (Grid.quad B x (m+1) (fun js => printedCFActualTaylorColumn31 A o P js a y))
  rw [← Grid.quad_map]
  apply Grid.quad_congr
  intro js hj _
  have hjs : js ≠ [] := by
    intro h
    rw [h,List.length_nil] at hj
    omega
  rw [printedCFOriginalGridTable_pos31 A o P false js hjs]
  exact printedCFActualTaylorColumnEvenAt31 A o P js a e y

#print axioms printedCFAggregateTaylorEvenAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
