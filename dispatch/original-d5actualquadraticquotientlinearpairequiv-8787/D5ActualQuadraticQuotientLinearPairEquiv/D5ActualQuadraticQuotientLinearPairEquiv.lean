import D5ActualQuadraticQuotientLinearReps
import D5ActualQuadraticQuotientLinearKernel
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Linear coordinates of the exact same quadratic quotient, obtained
from the checked linear representatives and zero test. The module
dictionary is the one from its original polynomial coefficient algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open Polynomial
universe u
variable {B : Type u} [CommRing B]

abbrev monicQuadraticCoeffModule (q : B) : Module B (MonicQuadraticQuot q) :=
  @Algebra.toModule B (MonicQuadraticQuot q) _ _ (inferInstanceAs (Algebra B (MonicQuadraticQuot q)))

def monicQuadraticLinearPair (q : B) :
    letI : Module B (MonicQuadraticQuot q) := monicQuadraticCoeffModule q
    B × B →ₗ[B] MonicQuadraticQuot q := by
  letI : Module B (MonicQuadraticQuot q) := monicQuadraticCoeffModule q
  refine { toFun := fun x => monicQuadraticLinear q x.1 x.2
           map_add' := fun x y => (monicQuadraticLinear_add q x.1 x.2 y.1 y.2).symm
           map_smul' := ?_ }
  intro r x
  have hC : monicQuadraticLinear q r 0 = algebraMap B (MonicQuadraticQuot q) r := by
    change Ideal.Quotient.mk (monicQuadraticIdeal q) (C r + C 0 * X) =
      Ideal.Quotient.mk (monicQuadraticIdeal q) (C r)
    simp only [map_zero, zero_mul, add_zero]
  change monicQuadraticLinear q (r * x.1) (r * x.2) = r • monicQuadraticLinear q x.1 x.2
  calc
    _ = monicQuadraticLinear q r 0 * monicQuadraticLinear q x.1 x.2 := by
      simpa only [zero_mul, mul_zero, sub_zero, add_zero] using
        (monicQuadraticLinear_mul q r 0 x.1 x.2).symm
    _ = _ := by
      rw [hC]
      exact (Algebra.smul_def r (monicQuadraticLinear q x.1 x.2)).symm

def monicQuadraticLinearPairEquiv [IsDomain B] (q : B) :
    letI : Module B (MonicQuadraticQuot q) := monicQuadraticCoeffModule q
    (B × B) ≃ₗ[B] MonicQuadraticQuot q := by
  letI : Module B (MonicQuadraticQuot q) := monicQuadraticCoeffModule q
  exact LinearEquiv.ofBijective (monicQuadraticLinearPair q) ⟨by
    intro x y h
    have hn : monicQuadraticLinearPair q (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    obtain ⟨h₁, h₂⟩ :=
      (monicQuadraticLinear_zero_iff q (x.1 - y.1) (x.2 - y.2)).mp hn
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂), by
    intro z
    obtain ⟨a,b,h⟩ := monicQuadraticLinear_surjective q z
    exact ⟨(a,b), h⟩⟩

#print axioms monicQuadraticLinearPair
#print axioms monicQuadraticLinearPairEquiv
end HigherReconstruction.D5ActualAffine
end
