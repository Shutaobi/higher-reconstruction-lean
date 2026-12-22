import D5GeoActualCartanCentralPolynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Simplifying the genuine central Tjurina ideal does not change
the ambient ring or quotient map. The equation is included before
the calculation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

def relation : Raw K := Z K ^ 2 + 4 * Y K ^ 3

def jacobianIdeal : Ideal (Raw K) :=
  Ideal.span {ActualCartanFibrePolynomial (0 : Vec K), partialAxis K 0, partialAxis K 1, partialAxis K 2}

def normalIdeal : Ideal (Raw K) :=
  Ideal.span {X K, Y K * Z K, relation K}

abbrev Ring := Raw K ⧸ jacobianIdeal K

def mk : Raw K →+* Ring K := Ideal.Quotient.mk (jacobianIdeal K)

private theorem x_mem : X K ∈ normalIdeal K := Ideal.subset_span (by simp)
private theorem yz_mem : Y K * Z K ∈ normalIdeal K := Ideal.subset_span (by simp)
private theorem relation_mem : relation K ∈ normalIdeal K := Ideal.subset_span (by simp)

private theorem cancel_scalar {I : Ideal (Raw K)} {c : K} (hc : c ≠ 0)
    {p : Raw K} (h : MvPolynomial.C c * p ∈ I) : p ∈ I := by
  have hx := I.mul_mem_left (MvPolynomial.C c⁻¹) h
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] using hx

variable [CharZero K]

theorem y_four_mem_normal : Y K ^ 4 ∈ normalIdeal K := by
  have h : (4 : Raw K) * Y K ^ 4 ∈ normalIdeal K := by
    rw [show (4 : Raw K) * Y K ^ 4 = Y K * relation K - Z K * (Y K * Z K) by
      unfold relation
      ring]
    exact (normalIdeal K).sub_mem
      ((normalIdeal K).mul_mem_left _ (relation_mem K))
      ((normalIdeal K).mul_mem_left _ (yz_mem K))
  exact cancel_scalar K (by norm_num : (4 : K) ≠ 0) (by simpa only [map_ofNat] using h)

private theorem equation_mem_normal : ActualCartanFibrePolynomial (0 : Vec K) ∈ normalIdeal K := by
  rw [actualD5Central_polynomial,
    show (Y K) * (Z K) ^ 2 = Z K * (Y K * Z K) by ring, pow_two (X K)]
  exact (normalIdeal K).add_mem ((normalIdeal K).add_mem
    ((normalIdeal K).mul_mem_left _ (x_mem K))
    ((normalIdeal K).mul_mem_left _ (yz_mem K))) (y_four_mem_normal K)

theorem actualD5CentralJacobianIdeal_eq : jacobianIdeal K = normalIdeal K := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact equation_mem_normal K
    · rw [actualD5Central_partial_x]
      exact (normalIdeal K).mul_mem_left _ (x_mem K)
    · rw [actualD5Central_partial_y]
      exact relation_mem K
    · rw [actualD5Central_partial_z]
      exact (normalIdeal K).mul_mem_left _ (yz_mem K)
  · apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · have h : partialAxis K 0 ∈ jacobianIdeal K := Ideal.subset_span (by simp)
      rw [actualD5Central_partial_x] at h
      exact cancel_scalar K (by norm_num : (2 : K) ≠ 0) (by simpa only [map_ofNat] using h)
    · have h : partialAxis K 2 ∈ jacobianIdeal K := Ideal.subset_span (by simp)
      rw [actualD5Central_partial_z] at h
      exact cancel_scalar K (by norm_num : (2 : K) ≠ 0) (by simpa only [map_ofNat] using h)
    · have h : partialAxis K 1 ∈ jacobianIdeal K := Ideal.subset_span (by simp)
      rw [actualD5Central_partial_y] at h
      exact h

#print axioms y_four_mem_normal
#print axioms actualD5CentralJacobianIdeal_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
