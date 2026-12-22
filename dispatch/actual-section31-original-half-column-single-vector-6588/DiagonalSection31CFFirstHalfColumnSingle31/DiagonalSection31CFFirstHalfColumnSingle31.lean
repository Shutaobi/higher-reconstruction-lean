import HigherReconstruction.DiagonalSection31CFFirstHalfColumnRead31

/-! The actual finite half-column map on one native polynomial atom.
This is an equality of full output columns, not merely a coefficient
read at a selected position. It uses the existing shift and double maps. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

theorem printedCFFirstHalfColumnSingle31 (w : Fin n → P.S × ℤ)
    (y : P.S × ℤ) (F : MvPolynomial (Fin n) k) :
    printedCFFirstHalfColumn31 P w (Finsupp.single y F) =
      Finsupp.single (y.1,2*y.2+charge true (List.ofFn w))
        (koszulSign k (cross true P.g (List.ofFn w)) *
          MvPolynomial.eval (fun i => ((w i).2:k)/2) F) := by
  classical
  let e : Fin n → k := fun i => ((w i).2:k)/2
  have he : printedCFFirstFiniteEval31 P e (Finsupp.single y F) =
      Finsupp.single y (MvPolynomial.eval e F) := by
    apply Finsupp.ext
    intro j
    by_cases hj : j=y
    · subst j
      simp only [printedCFFirstFiniteEval_at31,Finsupp.single_eq_same]
    · simp only [printedCFFirstFiniteEval_at31,Finsupp.single_eq_of_ne hj,map_zero]
  change koszulSign k (cross true P.g (List.ofFn w)) •
    shift (charge true (List.ofFn w))
      (HigherReconstruction.Characteristic.Unfold.double
        (printedCFFirstFiniteEval31 P e (Finsupp.single y F))) = _
  rw [he,double_single,shift_single,Finsupp.smul_single,smul_eq_mul]

#print axioms printedCFFirstHalfColumnSingle31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
