import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Maps

/-! Extending a coefficient quotient to affine polynomial variables
kills precisely the coefficient ideal extended by C. We prove the
actual ideal equality, not just nonemptiness or equality on field
points. No flat-test-ring hypothesis is used. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut

universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] (σ : Type w)

theorem mvPolynomial_coefficient_kernel (m : R →+* S) :
    RingHom.ker (MvPolynomial.map (σ := σ) m) =
      Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) (RingHom.ker m) := by
  classical
  let C : R →+* MvPolynomial σ R := MvPolynomial.C
  let J := Ideal.map C (RingHom.ker m)
  change RingHom.ker (MvPolynomial.map (σ := σ) m) = J
  apply le_antisymm
  · intro p hp
    have hz : MvPolynomial.map m p = 0 := RingHom.mem_ker.mp hp
    have terms (e : σ →₀ ℕ) : MvPolynomial.monomial e (MvPolynomial.coeff e p) ∈ J := by
      have hcoeff := congrArg (MvPolynomial.coeff e) hz
      have he : MvPolynomial.coeff e p ∈ RingHom.ker m := RingHom.mem_ker.mpr (by
        simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] using hcoeff)
      have hc : C (MvPolynomial.coeff e p) ∈ J := Ideal.mem_map_of_mem C he
      have hm := J.mul_mem_left (MvPolynomial.monomial e (1 : R)) hc
      change MvPolynomial.monomial e (1 : R) * MvPolynomial.C (MvPolynomial.coeff e p) ∈ J at hm
      rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one] at hm
      exact hm
    have termSum (E : Finset (σ →₀ ℕ)) : (∑ e ∈ E, MvPolynomial.monomial e (MvPolynomial.coeff e p)) ∈ J := by
      induction E using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact J.zero_mem
      | insert e E he ih =>
        rw [Finset.sum_insert he]
        exact J.add_mem (terms e) ih
    rw [p.as_sum]
    exact termSum p.support
  · apply Ideal.map_le_iff_le_comap.mpr
    intro c hc
    change MvPolynomial.C c ∈ RingHom.ker (MvPolynomial.map (σ := σ) m)
    apply RingHom.mem_ker.mpr
    rw [MvPolynomial.map_C, RingHom.mem_ker.mp hc, map_zero]

#print axioms mvPolynomial_coefficient_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
