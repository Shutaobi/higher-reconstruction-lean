import HigherReconstruction.HHAngularAxisLaurent

/-! One uniform finite column on the original CF basis. Evaluating
coefficients is linear on all finitely supported columns, including
at half exponents; no family of unrelated scalar witnesses is chosen. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k I J : Type} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

abbrev PrintedCFFirstFiniteColumn31 (J : Type) :=
  (P.S × ℤ) →₀ MvPolynomial J k

def printedCFFirstFiniteEval31 (e : J → k) :
    PrintedCFFirstFiniteColumn31 P J →ₗ[k] ((P.S × ℤ) →₀ k) :=
  Finsupp.mapRange.linearMap (MvPolynomial.aeval e).toLinearMap

theorem printedCFFirstFiniteEval_at31 (e : J → k)
    (F : PrintedCFFirstFiniteColumn31 P J) (y : P.S × ℤ) :
    printedCFFirstFiniteEval31 P e F y = MvPolynomial.eval e (F y) := by
  rfl

variable [CharZero k]

def printedCFFirstFiniteAtom31 (p : MvPolynomial J k) (x : Exterior k I) :
    PrintedCFFirstFiniteColumn31 P J :=
  (P.basic.repr x).mapRange (fun t => p * MvPolynomial.C t) (by
    change p * MvPolynomial.C (0:k) = 0
    rw [map_zero,mul_zero])

theorem printedCFFirstFiniteAtom_eval31 (e : J → ℤ)
    (p : MvPolynomial J k) (x : Exterior k I) :
    printedCFFirstFiniteEval31 P (fun j => (e j:k)) (printedCFFirstFiniteAtom31 P p x) =
      P.basic.repr (atZ e p • x) := by
  apply Finsupp.ext
  intro y
  simp only [printedCFFirstFiniteEval_at31,printedCFFirstFiniteAtom31,
    Finsupp.mapRange_apply,atZ,map_mul,MvPolynomial.eval_C,map_smul,Finsupp.smul_apply,smul_eq_mul]

#print axioms printedCFFirstFiniteEval_at31
#print axioms printedCFFirstFiniteAtom_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
