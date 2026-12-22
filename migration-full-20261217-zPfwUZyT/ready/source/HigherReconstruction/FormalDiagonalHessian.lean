import HigherReconstruction.FormalSeriesPartial
import HigherReconstruction.KoszulHessianProduct

/-!
# The product calculation over P[u,u⁻¹] for P = k[[y]]

P[u,u⁻¹] is the ordinary finitely supported additive monoid algebra
P[ℤ]. We extend each coordinate derivative coefficientwise and keep
the Laurent period constant. This does not replace it by a completion.
-/

namespace HigherReconstruction.FormalDiagonalHessian

open FormalSeriesPartial KoszulHessian KoszulWick KoszulHessianProduct

noncomputable section

section Laurent

variable {k P : Type*} [CommRing k] [CommRing P] [Algebra k P]

abbrev Periodic (P : Type*) [CommRing P] := AddMonoidAlgebra P ℤ

def coefficientwise (d : Derivation k P P) : Periodic P →ₗ[k] Periodic P :=
  Finsupp.mapRange.linearMap d.toLinearMap

@[simp] theorem coefficientwise_single (d : Derivation k P P) (n : ℤ) (a : P) :
    coefficientwise d (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n (d a) := by
  exact Finsupp.mapRange_single (hf := map_zero d.toLinearMap)

theorem coefficientwise_mul (d : Derivation k P P) (φ ψ : Periodic P) :
    coefficientwise d (φ * ψ) = coefficientwise d φ * ψ + φ * coefficientwise d ψ := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ χ hφ hχ => simp only [add_mul, map_add, hφ, hχ]; abel
  | single m b =>
    induction ψ using Finsupp.induction_linear with
    | zero => simp
    | add ψ χ hψ hχ => simp only [mul_add, map_add, hψ, hχ]; abel
    | single n a =>
      change coefficientwise d (AddMonoidAlgebra.single m b * AddMonoidAlgebra.single n a) =
        coefficientwise d (AddMonoidAlgebra.single m b) * AddMonoidAlgebra.single n a +
          AddMonoidAlgebra.single m b * coefficientwise d (AddMonoidAlgebra.single n a)
      simp only [AddMonoidAlgebra.single_mul_single, coefficientwise_single, d.leibniz,
        smul_eq_mul, mul_comm a (d b), AddMonoidAlgebra.single_add]
      rw [add_comm]

/-- The algebraic extension of d to Laurent periods. -/
def periodicDeriv (d : Derivation k P P) : Derivation k (Periodic P) (Periodic P) :=
  Derivation.mk' (coefficientwise d) (fun φ ψ ↦ by
    change coefficientwise d (φ * ψ) = φ * coefficientwise d ψ + ψ * coefficientwise d φ
    rw [coefficientwise_mul, mul_comm (coefficientwise d φ) ψ, add_comm])

@[simp] theorem periodicDeriv_single (d : Derivation k P P) (n : ℤ) (a : P) :
    periodicDeriv d (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n (d a) :=
  coefficientwise_single d n a

theorem period_fixed (d : Derivation k P P) :
    periodicDeriv d (AddMonoidAlgebra.single 1 1) = 0 := by
  simp [Derivation.map_one_eq_zero]

end Laurent

section Model

variable {k I : Type*} [CommRing k] [Fintype I] [DecidableEq I]

abbrev P (k I : Type*) [CommRing k] := MvPowerSeries I k

def deriv (j : I) : Derivation k (Periodic (P k I)) (Periodic (P k I)) :=
  periodicDeriv (coordDeriv j)

/-- Degree-two values of the differential: uF in slot none,
and u∂ᵢF in slot some i. -/
def diagonalWeight (F : P k I) : Option I → Periodic (P k I)
  | none => AddMonoidAlgebra.single 1 F
  | some i => AddMonoidAlgebra.single 1 (coordDeriv (R := k) i F)

omit [Fintype I] in
theorem weights_exact (F : P k I) (j : I) :
    deriv j (diagonalWeight F none) = diagonalWeight F (some j) :=
  periodicDeriv_single _ _ _

omit [Fintype I] in
theorem hessian_symmetric (F : P k I) (i j : I) :
    deriv i (diagonalWeight F (some j)) = deriv j (diagonalWeight F (some i)) := by
  simp only [deriv, diagonalWeight, periodicDeriv_single, mixed_partials i j F]

/-- Lemma 2.2's Hessian multiplication calculation with the actual
algebraic multivariate formal power series and the Laurent period,
not a polynomial test case. Instantiate scale = −1/2 over ℂ. -/
theorem formal_product_boundary (F : P k I) (scale : Periodic (P k I))
    (x y : Clif (hessBilin (deriv (k := k)) (diagonalWeight F) scale))
    (hx : CliffordAlgebra.contractLeft (row (diagonalWeight F)) x = 0)
    (hy : CliffordAlgebra.contractLeft (row (diagonalWeight F)) y = 0) :
    ∃ b, c (row (diagonalWeight F)) b =
      symbol (hessBilin (deriv (k := k)) (diagonalWeight F) scale) (x * y) -
        symbol (hessBilin (deriv (k := k)) (diagonalWeight F) scale) x *
          symbol (hessBilin (deriv (k := k)) (diagonalWeight F) scale) y :=
  hessian_product_boundary (deriv (k := k)) (diagonalWeight F) scale (weights_exact F)
    x y hx hy

end Model

#print axioms coefficientwise_mul
#print axioms periodicDeriv
#print axioms hessian_symmetric
#print axioms formal_product_boundary

end

end HigherReconstruction.FormalDiagonalHessian
