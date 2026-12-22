import HigherReconstruction.DiagonalSection31CFActualFixedTaylorDiagonalZero31

/-! The exact finite curvature identity of the fixed completed rule.
This is an equality of its original differential and divided row sum. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem FixedCompletedTaylorData31.finiteCurvature31 (T : FixedCompletedTaylorData31 P o W)
    (x : Left o W k) (m : ℕ) :
    dAt P .fixed 1 (∑ i ∈ range m,T.dividedValue31 x.val i) +
      (2:k)⁻¹ • ∑ i ∈ range m,T.dividedBinary31 x.val i = 0 := by
  rw [map_sum,smul_sum,← sum_add_distrib]
  exact sum_eq_zero (fun i _ => T.dividedEquationOfPoint31 x i)

#print axioms FixedCompletedTaylorData31.finiteCurvature31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
