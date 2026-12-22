import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedBracePolynomial31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedCutAtInt31

/-! Native even comparison for a full original brace, on all integral
values of the same ground period axes. Cut ordering and multiplicity
are literal, including the empty ground slots. -/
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


theorem printedCFActualTaylorTrackedBraceAtInt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (W : List (Track J (E P)))
    (u : Var J) (v : P.S) (t : ℤ) :
    HigherReconstruction.OddRoof.Taylor.brace (wt false P.g) (TaylorAt A o P js)
      [(Grid.index ks,TaylorAt A o P ks)] (W.map (readG u))
      (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W)) =
      MvPolynomial.eval (fun p => (u p:k))
        (printedCFActualTaylorTrackedBracePolynomial31 A o P js ks W v t) := by
  rw [printedCFActualTaylorActualBraceAt31,printedCFActualTaylorTrackedBracePolynomial31,
    map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ hcut
  have hw := HigherReconstruction.OddRoof.Taylor.cuts_eq hcut
  have h := printedCFActualTaylorTrackedCutAtInt31 A o P js ks l m r u v t
  dsimp only at h
  rw [hw] at h
  exact h

#print axioms printedCFActualTaylorTrackedBraceAtInt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
