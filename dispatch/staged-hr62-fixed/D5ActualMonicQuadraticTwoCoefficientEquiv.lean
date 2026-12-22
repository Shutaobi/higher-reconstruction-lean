import D5ActualMonicQuadraticTwoCoefficientNormalForm
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual quotient-module equivalence produced by monic
division, retaining the named basis 1,X. All scalar actions
are the original polynomial coefficient actions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open Polynomial
universe u
variable {R : Type u} [CommRing R]

abbrev QuadPrincipalQuotient (f : Polynomial R) :=
  Polynomial R ⧸ Ideal.span ({f} : Set (Polynomial R))

private def quadPrincipalMk (f : Polynomial R) : Polynomial R →+* QuadPrincipalQuotient f :=
  Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial R)))

def quadTwoMonomialLinear (f : Polynomial R) : R × R →ₗ[R] QuadPrincipalQuotient f where
  toFun x := quadPrincipalMk f (twoMonomialRepresentative x)
  map_add' := by
    intro x y
    change quadPrincipalMk f (twoMonomialRepresentative (x + y)) =
      quadPrincipalMk f (twoMonomialRepresentative x) + quadPrincipalMk f (twoMonomialRepresentative y)
    rw [← map_add]
    congr 1
    change monomial 0 (x.1 + y.1) + monomial 1 (x.2 + y.2) =
      (monomial 0 x.1 + monomial 1 x.2) + (monomial 0 y.1 + monomial 1 y.2)
    rw [monomial_add, monomial_add]
    ac_rfl
  map_smul' := by
    intro a x
    change quadPrincipalMk f (twoMonomialRepresentative (a • x)) =
      a • quadPrincipalMk f (twoMonomialRepresentative x)
    rw [Algebra.smul_def]
    change quadPrincipalMk f (twoMonomialRepresentative (a • x)) =
      quadPrincipalMk f (Polynomial.C a) * quadPrincipalMk f (twoMonomialRepresentative x)
    rw [← map_mul]
    congr 1
    change monomial 0 (a * x.1) + monomial 1 (a * x.2) =
      C a * (monomial 0 x.1 + monomial 1 x.2)
    rw [mul_add, C_mul_monomial, C_mul_monomial]

variable [Nontrivial R]

theorem quadTwoMonomialLinear_injective {f : Polynomial R} (hm : f.Monic)
    (hd : f.degree = (2 : WithBot ℕ)) : Function.Injective (quadTwoMonomialLinear f) := by
  intro x y e
  change quadPrincipalMk f (twoMonomialRepresentative x) =
    quadPrincipalMk f (twoMonomialRepresentative y) at e
  have h0 : quadPrincipalMk f (twoMonomialRepresentative x - twoMonomialRepresentative y) = 0 := by
    rw [map_sub, e, sub_self]
  have hdvd : f ∣ twoMonomialRepresentative x - twoMonomialRepresentative y :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have h := modByMonic_eq_of_dvd_sub hm hdvd
  rw [twoMonomial_mod_fixed hm hd x, twoMonomial_mod_fixed hm hd y] at h
  exact (twoMonomial_coeff_read x).symm.trans
    ((congrArg twoMonomialCoefficients h).trans (twoMonomial_coeff_read y))

omit [Nontrivial R] in
theorem quadTwoMonomialLinear_surjective {f : Polynomial R} (hm : f.Monic)
    (hd : f.degree = (2 : WithBot ℕ)) : Function.Surjective (quadTwoMonomialLinear f) := by
  intro x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({f} : Set (Polynomial R))) x
  refine ⟨twoMonomialCoefficients (p %ₘ f), ?_⟩
  change quadPrincipalMk f (twoMonomialRepresentative (twoMonomialCoefficients (p %ₘ f))) = x
  rw [twoMonomial_actual_remainder hm hd, ← hp]
  change quadPrincipalMk f (p %ₘ f) = quadPrincipalMk f p
  have h0 : quadPrincipalMk f f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  have h := congrArg (quadPrincipalMk f) (modByMonic_add_div p hm)
  simpa only [map_add, map_mul, h0, zero_mul, add_zero] using h

def quadTwoMonomialEquiv {f : Polynomial R} (hm : f.Monic)
    (hd : f.degree = (2 : WithBot ℕ)) : R × R ≃ₗ[R] QuadPrincipalQuotient f :=
  LinearEquiv.ofBijective (quadTwoMonomialLinear f)
    ⟨quadTwoMonomialLinear_injective hm hd, quadTwoMonomialLinear_surjective hm hd⟩

#print axioms quadTwoMonomialLinear_injective
#print axioms quadTwoMonomialLinear_surjective
#print axioms quadTwoMonomialEquiv
end HigherReconstruction.D5ActualAffine
end
