import HigherReconstruction.DiagonalSection31CFActualTaylorEvenAt31

/-! A nonzero original finite polynomial coefficient has an actual
even-chart input on the integer grid with nonzero coefficient. Both
the exterior labels and the relative output tag stay fixed. -/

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

theorem printedCFActualTaylorColumnEvenWitness31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) {n : ℕ} (a : Fin n → P.S) (y : E P)
    (h : printedCFActualTaylorColumn31 A o P js a y ≠ 0) :
    ∃ u : Fin n → ℤ, TaylorAt A o P js (List.ofFn (fun p => (a p,u p)))
      (y.1,y.2+∑ p,u p) ≠ 0 := by
  by_contra! H
  apply h
  apply nat_grid
  intro q
  let e : Fin n → ℤ := fun p => (q p:ℤ)
  change MvPolynomial.eval (fun p => (e p:k)) (printedCFActualTaylorColumn31 A o P js a y) = 0
  exact (printedCFActualTaylorColumnEvenAt31 A o P js a e y).symm.trans (H e)

#print axioms printedCFActualTaylorColumnEvenWitness31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
