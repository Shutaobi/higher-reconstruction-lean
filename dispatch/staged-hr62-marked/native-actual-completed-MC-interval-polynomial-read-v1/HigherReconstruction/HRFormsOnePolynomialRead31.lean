import HigherReconstruction.HRFormsVertex
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Polynomial.Eval.Algebra

/-! Original Ω₁ generator read into the polynomial interval, with
the manuscript convention t=t₀, vertex 1 at t=0 and vertex 0 at t=1.
This is the canonical coefficient map; neither its inverse nor a
Maurer–Cartan edge-lifting property is asserted by this leaf. -/

noncomputable section
namespace HigherReconstruction.HRForms
open Polynomial
variable (k : Type) [Field k]

abbrev PolynomialIntervalForms31 := TrivSqZeroExt (Polynomial k) (Polynomial k)

local instance polynomialIntervalAlgebra31 : Algebra k (PolynomialIntervalForms31 k) :=
  TrivSqZeroExt.algebra' k (Polynomial k) (Polynomial k) (Polynomial k)

def polynomialIntervalT31 : PolynomialIntervalForms31 k :=
  TrivSqZeroExt.inl (Polynomial.X : Polynomial k)

def polynomialIntervalDT31 : PolynomialIntervalForms31 k :=
  TrivSqZeroExt.inr (1 : Polynomial k)

def polynomialIntervalValues31 (i : Fin 2) (b : Bool) : PolynomialIntervalForms31 k :=
  if i = 0 then (if b then polynomialIntervalDT31 k else polynomialIntervalT31 k)
  else (if b then -polynomialIntervalDT31 k else 1 - polynomialIntervalT31 k)

theorem polynomialInterval_admissible31 :
    Admissible (polynomialIntervalValues31 k) where
  tt _ _ := mul_comm _ _
  td _ _ := mul_comm _ _
  dd i j := by
    fin_cases i <;> fin_cases j <;> simp [polynomialIntervalValues31,polynomialIntervalDT31]
  sumT := by
    rw [Fin.sum_univ_two]
    change polynomialIntervalT31 k + (1-polynomialIntervalT31 k) = 1
    abel
  sumD := by
    rw [Fin.sum_univ_two]
    change polynomialIntervalDT31 k + (-polynomialIntervalDT31 k) = 0
    exact add_neg_cancel _

def formsOnePolynomialRead31 : Forms k 1 →ₐ[k] PolynomialIntervalForms31 k :=
  descend (polynomialIntervalValues31 k) (polynomialInterval_admissible31 k)

theorem formsOnePolynomialRead_generator31 (i : Fin 2) (b : Bool) :
    formsOnePolynomialRead31 k (x k i b) = polynomialIntervalValues31 k i b :=
  descend_x _ _ _ _

def polynomialIntervalEvaluate31 (c : k) : PolynomialIntervalForms31 k →ₐ[k] k :=
  (Polynomial.aeval c).comp (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k))

theorem formsOnePolynomialRead_vertex31 (i : Fin 2) :
    (polynomialIntervalEvaluate31 k (if i=0 then 1 else 0)).comp (formsOnePolynomialRead31 k) =
      atVertex k i := by
  apply alg_ext
  intro j b
  rw [AlgHom.comp_apply, formsOnePolynomialRead_generator31, vertex_x]
  fin_cases i <;> fin_cases j <;> cases b <;>
    simp [polynomialIntervalEvaluate31,polynomialIntervalValues31,polynomialIntervalT31,
      polynomialIntervalDT31,vertexValues]

#print axioms polynomialInterval_admissible31
#print axioms formsOnePolynomialRead_generator31
#print axioms formsOnePolynomialRead_vertex31
end HigherReconstruction.HRForms
end
