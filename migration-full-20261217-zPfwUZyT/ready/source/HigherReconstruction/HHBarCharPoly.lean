import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Polynomial-valued sections are the actual finite-support polynomial
module. Over an infinite field their pointwise realization is faithful.
This explicitly excludes rational functions and formal power series.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Polys

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
open PolynomialModule


def sections (k M : Type*) [Field k] [AddCommGroup M] [Module k M] :
    PolynomialModule k M →ₗ[k] (k → M) := LinearMap.pi fun t => eval t

theorem apply_sections (p : PolynomialModule k M) (t : k) :
    sections k M p t = eval t p := rfl

theorem scalar_eval (p : PolynomialModule k k) (t : k) :
    Polynomial.eval t (equivPolynomial p) = eval t p := by
  induction p using induction_linear with
  | zero => rw [map_zero,Polynomial.eval_zero,map_zero]
  | add p q a b => rw [map_add,Polynomial.eval_add,map_add,a,b]
  | single i m => rw [equivPolynomial_single,Polynomial.eval_monomial,eval_single,smul_eq_mul,mul_comm]

theorem faithful [Infinite k] : Function.Injective (sections k M) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro p e
  have test (f : M →ₗ[k] k) : PolynomialModule.map k f p = 0 := by
    apply (equivPolynomial (R:=k) (S:=k)).injective
    apply Polynomial.funext
    intro t
    have he : eval t p = 0 := congrFun e t
    rw [scalar_eval,scalar_eval,map_zero]
    exact (eval_map k f p t).trans (by rw [he,map_zero])
  change (p : ℕ →₀ M) = (0 : ℕ →₀ M)
  apply Finsupp.ext
  intro i
  let b := Module.Basis.ofVectorSpace k M
  apply b.repr.injective
  rw [Finsupp.zero_apply,map_zero]
  apply Finsupp.ext
  intro j
  exact congrArg (fun q : PolynomialModule k k => q i) (test (b.coord j))

def Poly (x : k → M) : Prop := x ∈ LinearMap.range (sections k M)
variable {x y : k → M}

theorem Poly.add (hx : Poly x) (hy : Poly y) : Poly (x+y) :=
  (LinearMap.range (sections k M)).add_mem hx hy

theorem Poly.sub (hx : Poly x) (hy : Poly y) : Poly (x-y) :=
  (LinearMap.range (sections k M)).sub_mem hx hy

theorem Poly.neg (hx : Poly x) : Poly (-x) :=
  (LinearMap.range (sections k M)).neg_mem hx

theorem Poly.zero : Poly (0 : k → M) := (LinearMap.range (sections k M)).zero_mem

theorem Poly.const (v : M) : Poly (fun _ : k => v) := by
  refine ⟨single k 0 v,?_⟩
  funext t
  rw [apply_sections,eval_single,pow_zero,one_smul]

theorem Poly.left (hx : Poly x) (f : M →ₗ[k] M) : Poly (fun t => f (x t)) := by
  obtain ⟨p,rfl⟩ := hx
  exact ⟨PolynomialModule.map k f p,funext fun t => eval_map' f p t⟩

theorem Poly.X (hx : Poly x) : Poly (fun t => t • x t) := by
  obtain ⟨p,rfl⟩ := hx
  refine ⟨(Polynomial.X : Polynomial k) • p,?_⟩
  funext t
  rw [apply_sections,eval_smul,Polynomial.eval_X]
  rfl

theorem coefficients [Infinite k] (A : Submodule k M) (p : PolynomialModule k M)
    (h : ∀ t : k, eval t p ∈ A) (n : ℕ) : p n ∈ A := by
  have e : PolynomialModule.map k A.mkQ p = 0 := by
    apply faithful
    ext t
    rw [apply_sections,map_zero,Pi.zero_apply]
    exact (eval_map k A.mkQ p t).trans (Submodule.Quotient.mk_eq_zero A |>.mpr (h t))
  exact (Submodule.Quotient.mk_eq_zero A).mp
    (congrArg (fun q : PolynomialModule k (M ⧸ A) => q n) e)

#print axioms faithful
#print axioms coefficients
#print axioms Poly.X
end HigherReconstruction.Characteristic.K.Polys
