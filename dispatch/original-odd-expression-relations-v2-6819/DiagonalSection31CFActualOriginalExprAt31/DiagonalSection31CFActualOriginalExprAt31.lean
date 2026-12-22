import HigherReconstruction.DiagonalSection31CFActualOriginalGenEvenAt31
import HigherReconstruction.DiagonalSection31CFActualOriginalGenOddAt31

/-! Both actual cochain readings extend through the SAME finite
linear expression. Use the native Finsupp coefficient linear map;
this does not assume any equation relating two expressions. -/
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




theorem printedCFOriginalExprEvenAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (f : PrintedCFOriginalExpr31 k I) (W : List (Track J (E P)))
    (u : Var J) (v : P.S) (t : ℤ) :
    printedCFOriginalExprEval31 A o P false f (W.map (readG u))
      (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W)) =
      MvPolynomial.eval (fun p => (u p:k)) (printedCFOriginalExprPolynomial31 A o P W v t f) := by
  classical
  let w := W.map (readG u)
  let x : E P := (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W))
  let L : Arrays P →ₗ[k] k := (Finsupp.lapply x).comp (LinearMap.proj w)
  let R : MvPolynomial J k →ₗ[k] k := (MvPolynomial.aeval (fun p => (u p:k))).toLinearMap
  have h : L.comp (printedCFOriginalExprEval31 A o P false) =
      R.comp (printedCFOriginalExprPolynomial31 A o P W v t) := by
    apply Finsupp.lhom_ext
    intro g c
    simp only [LinearMap.comp_apply,printedCFOriginalExprEval31,printedCFOriginalExprPolynomial31,
      Finsupp.linearCombination_single,map_smul]
    exact congrArg (fun z : k => c • z) (printedCFOriginalGenEvenAt31 A o P g W u v t)
  exact LinearMap.congr_fun h f

theorem printedCFOriginalExprOddAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (f : PrintedCFOriginalExpr31 k I) (W : List (Track J (E P)))
    (u : J → k) (v : P.S) (t : ℤ)
    (hAxis : ∀ z ∈ W, MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P z) = (z.1.2:k)/2) :
    let w := W.map Prod.fst
    printedCFOriginalExprEval31 A o P true f w (v,2*t+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval u (printedCFOriginalExprPolynomial31 A o P W v t f) := by
  classical
  intro w
  let L : Arrays P →ₗ[k] k := (Finsupp.lapply (v,2*t+charge true w)).comp (LinearMap.proj w)
  let R : MvPolynomial J k →ₗ[k] k :=
    koszulSign k (cross true P.g w) • (MvPolynomial.aeval u).toLinearMap
  have h : L.comp (printedCFOriginalExprEval31 A o P true) =
      R.comp (printedCFOriginalExprPolynomial31 A o P W v t) := by
    apply Finsupp.lhom_ext
    intro g c
    simp only [LinearMap.comp_apply,printedCFOriginalExprEval31,printedCFOriginalExprPolynomial31,
      Finsupp.linearCombination_single,map_smul]
    exact congrArg (fun z : k => c • z) (printedCFOriginalGenOddAt31 A o P g W u v t hAxis)
  exact LinearMap.congr_fun h f

#print axioms printedCFOriginalExprEvenAt31
#print axioms printedCFOriginalExprOddAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
