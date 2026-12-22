import HigherReconstruction.HHBarUnfoldBase
import HigherReconstruction.OddRoofBrace
import Mathlib.Algebra.MvPolynomial.Funext

/-! A single given coefficient symbol, read as an actual full-word odd
cochain. The exterior output and integer u-shift are fixed by the
stripped word. The exponent polynomial is evaluated on the whole actual
half-exponent list. Unused variable positions read zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k A : Type*} [Field k]

def printedOddHalfWordArgs31 (w : List (A × ℤ)) : List k :=
  w.map (fun z => (z.2:k)/2)

def printedOddHalfUnsigned31 (out : List A → A) (shift : List A → ℤ)
    (F : List A → MvPolynomial ℕ k) (v : List A) (d : ℤ) (b : List k) :
    Letters k (A × ℤ) :=
  Finsupp.single (out v,d+2*shift v)
    (MvPolynomial.eval (fun j => (b[j]?).getD 0) (F v))

def printedOddHalfSingleSymbol31 (g : A → ℤ)
    (out : List A → A) (shift : List A → ℤ) (F : List A → MvPolynomial ℕ k) :
    Co k (A × ℤ) :=
  fun w => koszulSign k (cross true g w) •
    printedOddHalfUnsigned31 out shift F (w.map Prod.fst) (charge true w) (printedOddHalfWordArgs31 w)

theorem printedOddHalfSingleSymbol_at31 (g : A → ℤ)
    (out : List A → A) (shift : List A → ℤ) (F : List A → MvPolynomial ℕ k)
    (w : List (A × ℤ)) (y : A × ℤ) :
    printedOddHalfSingleSymbol31 g out shift F w y =
      koszulSign k (cross true g w) *
        printedOddHalfUnsigned31 out shift F (w.map Prod.fst) (charge true w)
          (printedOddHalfWordArgs31 w) y := by
  rw [printedOddHalfSingleSymbol31,Finsupp.smul_apply,smul_eq_mul]

#print axioms printedOddHalfSingleSymbol_at31
end HigherReconstruction.Characteristic.Unfold
