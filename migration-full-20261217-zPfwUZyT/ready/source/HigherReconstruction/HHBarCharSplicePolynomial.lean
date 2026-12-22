import HigherReconstruction.HHBarCharPoly
import HigherReconstruction.HHBarCharPairCycle
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Extract finite coefficients on vector-valued polynomial functions.
The arbitrarily extended linear functional is used only on polynomial
inputs for which every choice gives the same answer. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Splice
open K.Polys
open PolynomialModule (single eval induction_linear)
variable {k M N P : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
variable {f g : k → M} {h : k → N}
set_option maxHeartbeats 680000


theorem poly_map (F : M →ₗ[k] N) (a : Poly f) : Poly (fun t => F (f t)) := by
  obtain ⟨p,rfl⟩ := a
  exact ⟨PolynomialModule.map k F p,funext fun t => PolynomialModule.eval_map k F p t⟩

theorem poly_pow (a : Poly f) (n : ℕ) : Poly (fun t => t^n • f t) := by
  induction n with
  | zero => simpa only [pow_zero,one_smul] using a
  | succ n ih => simpa only [pow_succ',mul_smul] using ih.X

theorem poly_pair (B : M →ₗ[k] N →ₗ[k] P) (a : Poly f) (b : Poly h) :
    Poly (fun t => B (f t) (h t)) := by
  obtain ⟨p,rfl⟩ := a
  induction p using induction_linear with
  | zero => simpa using (Poly.zero (k:=k) (M:=P))
  | add u v hu hv => simpa only [map_add,Pi.add_apply,LinearMap.add_apply] using hu.add hv
  | single i m =>
    simp only [apply_sections,PolynomialModule.eval_single,map_smul,LinearMap.smul_apply]
    exact poly_pow (poly_map (B m) b) i

variable [Infinite k]

def unsection (k M : Type*) [Field k] [AddCommGroup M] [Module k M] [Infinite k] :
    (k → M) →ₗ[k] PolynomialModule k M :=
  Classical.choose ((sections k M).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (faithful (k:=k) (M:=M))))

theorem unsection_fixed (p : PolynomialModule k M) : unsection k M (sections k M p) = p :=
  LinearMap.congr_fun (Classical.choose_spec ((sections k M).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (faithful (k:=k) (M:=M))))) p

def extract (k M : Type*) [Field k] [AddCommGroup M] [Module k M] [Infinite k] (r : ℕ) :
    (k → M) →ₗ[k] M :=
  (Finsupp.lapply r).comp (unsection k M)

theorem extract_section (p : PolynomialModule k M) (r : ℕ) :
    extract k M r (sections k M p) = p r := by
  exact congrArg (fun x : PolynomialModule k M => x r) (unsection_fixed p)

theorem extract_const (m : M) (r : ℕ) :
    extract k M r (fun _ => m) = if r = 0 then m else 0 := by
  have e : (fun _ : k => m) = sections k M (single k 0 m) := by
    funext t; rw [apply_sections,PolynomialModule.eval_single,pow_zero,one_smul]
  rw [e,extract_section,PolynomialModule.single_apply]; cases r <;> simp

theorem extract_map (F : M →ₗ[k] N) (a : Poly f) (r : ℕ) :
    extract k N r (fun t => F (f t)) = F (extract k M r f) := by
  obtain ⟨p,rfl⟩ := a
  have e : (fun t => F (sections k M p t)) = sections k N (PolynomialModule.map k F p) :=
    (funext fun t => PolynomialModule.eval_map k F p t).symm
  rw [e,extract_section,extract_section];rfl

theorem extract_mem (a : Poly f) (S : Submodule k M) (e : ∀ t, f t ∈ S) (r : ℕ) :
    extract k M r f ∈ S := by
  obtain ⟨p,rfl⟩ := a
  rw [extract_section]
  exact coefficients S p e r

theorem extract_X (a : Poly f) (r : ℕ) :
    extract k M r (fun t => t • f t) = Prism.previous (fun i => extract k M i f) r := by
  obtain ⟨p,rfl⟩ := a
  have e : (fun t => t • sections k M p t) =
      sections k M ((_root_.Polynomial.X : _root_.Polynomial k) • p) := by
    funext t; rw [apply_sections,apply_sections,PolynomialModule.eval_smul,_root_.Polynomial.eval_X]
  rw [e,extract_section,show (_root_.Polynomial.X : _root_.Polynomial k) = _root_.Polynomial.monomial 1 1 by
      simp [← _root_.Polynomial.C_mul_X_pow_eq_monomial],PolynomialModule.monomial_smul_apply]
  cases r with
  | zero => rw [if_neg (by decide),Prism.previous]
  | succ n =>
    rw [if_pos (by omega),Nat.succ_sub_one,one_smul,Prism.previous,extract_section]

theorem extract_finite (a : Poly f) : ∃ n, ∀ r ≥ n, extract k M r f = 0 := by
  obtain ⟨p,rfl⟩ := a
  let w : ℕ →₀ M := p
  refine ⟨w.support.sup id + 1,fun r hr => ?_⟩
  rw [extract_section]
  change w r = 0
  by_contra h
  have e : r ≤ w.support.sup id := Finset.le_sup (f:=id) (Finsupp.mem_support_iff.mpr h)
  omega

#print axioms extract_map
#print axioms extract_X
#print axioms extract_finite
end HigherReconstruction.Characteristic.DiagonalBar.Splice
