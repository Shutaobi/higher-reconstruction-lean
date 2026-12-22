import HigherReconstruction.DiagonalSection31CFActualColumnPlainLiftConst31
import HigherReconstruction.DiagonalSection31CFActualDoubleNativeMove31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31

/-! The literal half-column of the same actual even period-linear
row is its odd native lift. This applies to the same pure graph
rows, not an arbitrary class of cyclic cochains. -/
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

theorem printedCFActualHalfOfPlainLift31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (f : List P.S → Letters k P.S) (p : ℤ)
    (h : TaylorAt A o P js = lift false P.g P.g p f)
    (hpar : Parity P.g P.g p f) :
    printedCFActualTaylorHalf31 A o P js = lift true P.g P.g p f := by
  funext w
  let a : Fin w.length → P.S := fun i => (w.get i).1
  let X := move false P.g (origin P.g w+p) (f (w.map Prod.fst))
  let u : Fin w.length → k := fun i => ((w.get i).2:k)/2
  have hEval : printedCFFirstFiniteEval31 P u (printedCFActualTaylorColumn31 A o P js a) = X := by
    apply Finsupp.ext
    intro y
    rw [printedCFFirstFiniteEval_at31,printedCFActualColumnPlainLiftConst31 A o P js f w p h,
      MvPolynomial.eval_C]
  change koszulSign k (cross true P.g (List.ofFn w.get)) •
    shift (charge true (List.ofFn w.get)) (double
      (printedCFFirstFiniteEval31 P u (printedCFActualTaylorColumn31 A o P js a))) = _
  rw [List.ofFn_get,hEval,lift]
  have hd : double X = move true P.g (origin P.g w+p) (f (w.map Prod.fst)) :=
    printedCFDoubleNativeMove31 P.g (origin P.g w+p) (f (w.map Prod.fst))
      (fun b hb => hpar (w.map Prod.fst) b hb)
  rw [hd,degree_wt]
  have e : origin P.g w+charge true w+p = (origin P.g w+p) + step true * charge true w := by
    simp only [step,one_mul]
    omega
  rw [e,shift_move]

#print axioms printedCFActualHalfOfPlainLift31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
