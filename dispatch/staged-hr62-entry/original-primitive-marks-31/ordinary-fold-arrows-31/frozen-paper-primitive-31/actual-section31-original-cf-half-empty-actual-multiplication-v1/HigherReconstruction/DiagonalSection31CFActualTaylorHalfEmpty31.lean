import HigherReconstruction.DiagonalSection31CFActualTaylorEmptyColumn31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31
import HigherReconstruction.DiagonalSection31PrintedOddMuUncrossed31

/-! The actual half Taylor at the EMPTY aerial list is precisely the
original suspended odd Clifford multiplication. This is an equality of
cochains on all literal ground words, not only on the even subalgebra. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators
variable {n : ℕ}


open HigherReconstruction.OddRoof.Taylor

theorem printedCFActualTaylorHalfEmpty31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) :
    printedCFActualTaylorHalf31 A o P [] = mu₁ P := by
  funext w
  change koszulSign k (cross true P.g (List.ofFn w.get)) •
    shift (charge true (List.ofFn w.get))
      (HigherReconstruction.Characteristic.Unfold.double
        (printedCFFirstFiniteEval31 P (fun i => ((w.get i).2:k)/2)
          (printedCFActualTaylorColumn31 A o P [] (fun i => (w.get i).1)))) = _
  rw [printedCFActualTaylorEmptyColumn31,printedCFActualMuConstantColumn_eval31,List.ofFn_get]
  have hw : List.ofFn (fun i : Fin w.length => ((w.get i).1, (0:ℤ))) =
      w.map (fun z => (z.1, (0:ℤ))) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (fun x : List (E P) => x.map (fun z => (z.1,(0:ℤ)))) (List.ofFn_get w)
  rw [hw]
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₀,mu₁]
  | [x,y] =>
    rw [printedOddMuCross31 P x y]
    simp only [printedOddMuUncrossed31,charge,step,one_mul,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]

#print axioms printedCFActualTaylorHalfEmpty31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
