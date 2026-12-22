import HigherReconstruction.HHBarCharPrismLiteralRelativeJetRing
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Coefficient reduction into the literal truncated scalar extension.
The coefficient module is unchanged: a single coefficient in degree i
is sent to the class of X^i tensor that same coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open scoped TensorProduct

universe u v
variable (k : Type u) [CommRing k] (N : ℕ)
  (M : Type v) [AddCommGroup M] [Module k M]

abbrev RelativeJetTensor := RelativeJetRing k N ⊗[k] M

theorem relativeJetGround_algebraMap (a : k) :
    relativeJetGround k N a = algebraMap k (RelativeJetRing k N) a := rfl

def relativeJetPolynomialReduce : PolynomialModule k M →ₗ[k] RelativeJetTensor k N M :=
  Finsupp.lsum k (fun i : ℕ =>
    TensorProduct.mk k (RelativeJetRing k N) M (relativeJetParameter k N ^ i))

theorem relativeJetPolynomialReduce_single (i : ℕ) (v : M) :
    relativeJetPolynomialReduce k N M (PolynomialModule.single k i v) =
      (relativeJetParameter k N ^ i) ⊗ₜ[k] v := by
  change (Finsupp.lsum k (fun j : ℕ =>
    TensorProduct.mk k (RelativeJetRing k N) M (relativeJetParameter k N ^ j)))
      (Finsupp.single i v) = _
  simp only [Finsupp.lsum_single, TensorProduct.mk_apply]

theorem relativeJetPolynomialReduce_single_ge (i : ℕ) (v : M) (hi : N ≤ i) :
    relativeJetPolynomialReduce k N M (PolynomialModule.single k i v) = 0 := by
  rw [relativeJetPolynomialReduce_single, relativeJetParameter_pow_zero_of_ge k N i hi,
    TensorProduct.zero_tmul]

def relativeJetMultiplyParameter : RelativeJetRing k N →ₗ[k] RelativeJetRing k N where
  toFun := fun y => relativeJetParameter k N * y
  map_add' a b := mul_add _ a b
  map_smul' a b := by
    calc
      relativeJetParameter k N * (a • b) = (a • b) * relativeJetParameter k N := mul_comm _ _
      _ = a • (b * relativeJetParameter k N) := smul_mul_assoc _ _ _
      _ = a • (relativeJetParameter k N * b) :=
        congrArg (fun y : RelativeJetRing k N => a • y) (mul_comm _ _)

theorem relativeJetMultiplyParameter_apply (y : RelativeJetRing k N) :
    relativeJetMultiplyParameter k N y = relativeJetParameter k N * y := rfl

def relativeJetTensorParameter : RelativeJetTensor k N M →ₗ[k] RelativeJetTensor k N M :=
  TensorProduct.map (relativeJetMultiplyParameter k N) (LinearMap.id : M →ₗ[k] M)

theorem relativeJetTensorParameter_tmul (y : RelativeJetRing k N) (v : M) :
    relativeJetTensorParameter k N M (y ⊗ₜ[k] v) =
      (relativeJetParameter k N * y) ⊗ₜ[k] v := by
  simp only [relativeJetTensorParameter, TensorProduct.map_tmul, LinearMap.id_apply,
    relativeJetMultiplyParameter_apply]

private theorem relativeJetPolynomial_X_single (i : ℕ) (v : M) :
    (Polynomial.X : Polynomial k) • PolynomialModule.single k i v =
      PolynomialModule.single k (i+1) v := by
  have hX : (Polynomial.X : Polynomial k) = Polynomial.monomial 1 1 := by
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [hX, PolynomialModule.monomial_smul_single]
  simp only [one_smul, Nat.add_comm]

theorem relativeJetPolynomialReduce_X (P : PolynomialModule k M) :
    relativeJetPolynomialReduce k N M ((Polynomial.X : Polynomial k) • P) =
      relativeJetTensorParameter k N M (relativeJetPolynomialReduce k N M P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp only [smul_zero, map_zero]
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | single i v =>
      rw [relativeJetPolynomial_X_single, relativeJetPolynomialReduce_single,
        relativeJetPolynomialReduce_single, relativeJetTensorParameter_tmul, pow_succ']

#print axioms relativeJetGround_algebraMap
#print axioms relativeJetPolynomialReduce_single
#print axioms relativeJetPolynomialReduce_single_ge
#print axioms relativeJetTensorParameter_tmul
#print axioms relativeJetPolynomialReduce_X
end HigherReconstruction.Characteristic.DiagonalBar.Prism
