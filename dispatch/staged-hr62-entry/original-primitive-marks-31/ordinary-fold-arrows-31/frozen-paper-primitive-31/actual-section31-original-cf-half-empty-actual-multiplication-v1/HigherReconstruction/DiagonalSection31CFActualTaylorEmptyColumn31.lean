import HigherReconstruction.DiagonalSection31CFActualTaylorFixedSymbol31
import HigherReconstruction.DiagonalSection31CFActualMuEvenPeriod31

/-! At the original empty aerial list, the finite CF symbol is literally
the constant normalized even multiplication column.  This computes it on
every scalar grid point, not only on the nonnegative period lattice. -/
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

def printedCFActualMuConstantColumn31 (P : Palette k I) (a : Fin n → P.S) :
    PrintedCFFirstFiniteColumn31 P (Fin n) :=
  printedCFFirstFiniteAtom31 P (1 : MvPolynomial (Fin n) k)
    (P.basic.repr.symm (mu₀ P (List.ofFn (fun i => (a i,0)))))

theorem printedCFActualMuConstantColumn_eval31 (P : Palette k I) (a : Fin n → P.S) (e : Fin n → k) :
    printedCFFirstFiniteEval31 P e (printedCFActualMuConstantColumn31 P a) =
      mu₀ P (List.ofFn (fun i => (a i,0))) := by
  apply Finsupp.ext
  intro y
  simp only [printedCFFirstFiniteEval_at31,printedCFActualMuConstantColumn31,
    printedCFFirstFiniteAtom31,Finsupp.mapRange_apply,one_mul,MvPolynomial.eval_C,
    LinearEquiv.apply_symm_apply]

theorem printedCFActualTaylorEmptyColumn31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a : Fin n → P.S) :
    printedCFActualTaylorColumn31 A o P [] a = printedCFActualMuConstantColumn31 P a := by
  apply printedCFFirstFiniteColumn_unique31 P
  intro u
  have hl := printedCFActualTaylorColumn_even31 A o P [] a u
  have hr :
      TaylorAt A o P [] (List.ofFn (fun i => (a i,u i))) =
        shift (∑ i,u i)
          (printedCFFirstFiniteEval31 P (fun i => (u i:k)) (printedCFActualMuConstantColumn31 P a)) := by
    rw [TaylorAt_empty,printedCFActualMuConstantColumn_eval31,printedCFActualMuEvenPeriod31]
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have h := congrArg (shift (-(∑ i,u i)) (k:=k) (B:=P.S)) (hl.symm.trans hr)
  simpa only [shift_join,add_neg_cancel,shift_zero] using h

#print axioms printedCFActualMuConstantColumn_eval31
#print axioms printedCFActualTaylorEmptyColumn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
