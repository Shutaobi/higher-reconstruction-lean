import HigherReconstruction.DiagonalSection31CFActualOriginalExpressions31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedAtInt31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedBraceAtInt31
import HigherReconstruction.HHAngularGraphPureMotion

/-! The original even evaluation of each generator of the finite
mixed expressions. The output exponent is computed from the ACTUAL
tracked ground word and its full native baseline. -/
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



theorem printedCFOriginalGenEvenAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (g : PrintedCFOriginalGen31 I) (W : List (Track J (E P)))
    (u : Var J) (v : P.S) (t : ℤ) :
    printedCFOriginalGenEval31 A o P false g (W.map (readG u))
      (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W)) =
      MvPolynomial.eval (fun p => (u p:k)) (printedCFOriginalGenPolynomial31 A o P W v t g) := by
  cases g with
  | row js =>
    let w := W.map (readG u)
    have hn : (∑ i : Fin w.length,(w.get i).2) = (w.map Prod.snd).sum := by
      simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using
        congrArg (fun l : List (E P) => (l.map Prod.snd).sum) (List.ofFn_get w)
    have h := printedCFActualTaylorTrackedSymbolAtInt31 A o P js W (v,t) u
    change MvPolynomial.eval (fun p => (u p:k)) (printedCFActualTaylorTrackedSymbol31 A o P js W (v,t)) =
      TaylorAt A o P js w (v,t+∑ i : Fin w.length,(w.get i).2) at h
    rw [hn] at h
    have hs : (w.map Prod.snd).sum =
      (W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W) := by
      simpa only [w,List.map_map,Function.comp_def] using word_shift W u
    rw [hs,← add_assoc] at h
    exact h.symm
  | insert js ks => exact printedCFActualTaylorTrackedBraceAtInt31 A o P js ks W u v t

#print axioms printedCFOriginalGenEvenAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
