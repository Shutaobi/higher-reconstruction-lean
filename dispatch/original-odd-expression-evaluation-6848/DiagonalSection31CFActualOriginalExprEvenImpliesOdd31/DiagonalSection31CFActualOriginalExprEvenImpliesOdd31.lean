import HigherReconstruction.DiagonalSection31CFActualOriginalExprAt31
import HigherReconstruction.DiagonalSection31CFActualOriginalExprFixed31
import HigherReconstruction.DiagonalSection31CFActualOddGroundNativeTracks31

/-! Equality of the same original finite Taylor expressions on the
even side forces their equality on the odd side. On a fixed true native
odd word and output, the two dephased polynomials agree on every integer
grid by the EVEN expressions; hence at the chosen true half arguments.
All other output exponents have zero coefficients on both sides by the
native fixed condition. No odd formality identity is an input. -/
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




open scoped BigOperators Classical



theorem printedCFOriginalExprEvenImpliesOdd31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (f g : PrintedCFOriginalExpr31 k I)
    (h : printedCFOriginalExprEval31 A o P false f = printedCFOriginalExprEval31 A o P false g) :
    printedCFOriginalExprEval31 A o P true f = printedCFOriginalExprEval31 A o P true g := by
  funext w
  apply Finsupp.ext
  intro y
  let W := printedCFOddGroundNativeTracks31 P w
  let u := printedCFOddGroundHalfAssignment31 P w
  have hW : W.map Prod.fst = w := printedCFOddGroundNativeTracks_word31 P w
  have hAxis : ∀ z ∈ W,
      MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P z) = (z.1.2:k)/2 :=
    printedCFOddGroundNativeTracks_axis31 P w
  have hPoly (v : P.S) (t : ℤ) :
      printedCFOriginalExprPolynomial31 A o P W v t f =
        printedCFOriginalExprPolynomial31 A o P W v t g := by
    apply sub_eq_zero.mp
    apply nat_grid
    intro q
    let e : Var (Fin w.length) := fun p => (q p:ℤ)
    rw [atZ,map_sub,sub_eq_zero]
    have hl := printedCFOriginalExprEvenAt31 A o P f W e v t
    have hr := printedCFOriginalExprEvenAt31 A o P g W e v t
    let x : E P := (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval e (tally W))
    have he := congrArg (fun a : Arrays P => a (W.map (readG e)) x) h
    exact hl.symm.trans (he.trans hr)
  by_cases hParity : y.2%2 = charge true w%2
  · let t := (y.2-charge true w)/2
    have hy : (y.1,2*t+charge true w) = y := by
      apply Prod.ext
      · rfl
      · change 2*((y.2-charge true w)/2)+charge true w = y.2
        omega
    have hl := printedCFOriginalExprOddAt31 A o P f W u y.1 t hAxis
    have hr := printedCFOriginalExprOddAt31 A o P g W u y.1 t hAxis
    dsimp only at hl hr
    rw [hW,hy] at hl hr
    rw [hPoly y.1 t] at hl
    exact hl.trans hr.symm
  · rw [printedCFOddFixedCoeffWrongParity31 (printedCFOriginalExprFixed31 A o P f) w y hParity,
      printedCFOddFixedCoeffWrongParity31 (printedCFOriginalExprFixed31 A o P g) w y hParity]

#print axioms printedCFOriginalExprEvenImpliesOdd31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
