import HigherReconstruction.DiagonalSection31PrintedOddHalfSingleSymbol31
import HigherReconstruction.HHBarCharTaylor

/-! A given half-power symbol has one actual output column, and this
column belongs to the native support precisely when its polynomial
value is nonzero. No choice of representative of a Hochschild class
is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k A : Type*} [Field k]

def printedOddHalfSymbolOutput31 (out : List A → A) (shift : List A → ℤ)
    (b : List (A × ℤ)) : A × ℤ :=
  (out (b.map Prod.fst),charge true b+2*shift (b.map Prod.fst))

def printedOddHalfSymbolScalar31 (F : List A → MvPolynomial ℕ k) (b : List (A × ℤ)) : k :=
  MvPolynomial.eval (fun j => ((printedOddHalfWordArgs31 (k:=k) b)[j]?).getD 0)
    (F (b.map Prod.fst))

theorem printedOddHalfSingleSymbol_raw31 (g : A → ℤ) (out : List A → A)
    (shift : List A → ℤ) (F : List A → MvPolynomial ℕ k) (b : List (A × ℤ)) :
    printedOddHalfSingleSymbol31 g out shift F b =
      Finsupp.single (printedOddHalfSymbolOutput31 out shift b)
        (koszulSign k (cross true g b) * printedOddHalfSymbolScalar31 F b) := by
  simp only [printedOddHalfSingleSymbol31,printedOddHalfUnsigned31,
    printedOddHalfSymbolOutput31,printedOddHalfSymbolScalar31,Finsupp.smul_single,smul_eq_mul]

private theorem printedOddHalf_sign_nonzero31 (n : ℤ) : koszulSign k n ≠ 0 := by
  unfold koszulSign
  split <;> simp

theorem printedOddHalfSymbolOutput_mem31 (g : A → ℤ) (out : List A → A)
    (shift : List A → ℤ) (F : List A → MvPolynomial ℕ k) (b : List (A × ℤ))
    (h : printedOddHalfSymbolScalar31 F b ≠ 0) :
    printedOddHalfSymbolOutput31 out shift b ∈
      (printedOddHalfSingleSymbol31 g out shift F b).support := by
  rw [printedOddHalfSingleSymbol_raw31]
  apply Finsupp.mem_support_iff.mpr
  simpa using (mul_ne_zero (printedOddHalf_sign_nonzero31 (k:=k) (cross true g b)) h)

theorem printedOddHalfSymbolGrade31 (g : A → ℤ) (out : List A → A)
    (shift : List A → ℤ) (F : List A → MvPolynomial ℕ k) (p : ℤ)
    (h : ∀ v : List A, g (out v) + 2*shift v = degree g v+p) :
    HigherReconstruction.Characteristic.ArrayGraded (wt true g) p
      (printedOddHalfSingleSymbol31 g out shift F) := by
  intro w a ha
  have e : a = printedOddHalfSymbolOutput31 out shift w := by
    by_contra hn
    apply Finsupp.mem_support_iff.mp ha
    rw [printedOddHalfSingleSymbol_raw31,Finsupp.single_eq_of_ne hn]
  rw [e,wt,step,one_mul,degree_wt]
  change g (out (w.map Prod.fst)) + (charge true w+2*shift (w.map Prod.fst)) =
    origin g w + charge true w+p
  have hv := h (w.map Prod.fst)
  change g (out (w.map Prod.fst)) + 2*shift (w.map Prod.fst) = origin g w+p at hv
  omega

#print axioms printedOddHalfSingleSymbol_raw31
#print axioms printedOddHalfSymbolOutput_mem31
#print axioms printedOddHalfSymbolGrade31
end HigherReconstruction.Characteristic.Unfold
