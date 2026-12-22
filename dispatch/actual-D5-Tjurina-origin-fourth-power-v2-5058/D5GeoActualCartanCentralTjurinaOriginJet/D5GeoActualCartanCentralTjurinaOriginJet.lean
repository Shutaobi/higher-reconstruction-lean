import D5GeoActualCartanCentralTjurinaQuotientOps
import Mathlib.Tactic.LinearCombination

/-! The actual polynomial origin ideal has fourth power zero in
the actual Tjurina quotient. This gives a finite-jet gate for any
later formal-completion comparison, not itself a completion iso. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

def polynomialOrigin : Ideal (Raw K) := Ideal.span {X K, Y K, Z K}

def quotientOrigin : Ideal (Ring K) := (polynomialOrigin K).map (mk K)

private theorem orthogonal_sup_sq {A : Type u} [CommSemiring A] (I J : Ideal A)
    (h : I * J = ⊥) : (I ⊔ J)^2 = I^2 ⊔ J^2 := by
  have hr : J * I = ⊥ := (Ideal.mul_comm J I).trans h
  simp only [pow_two, Ideal.sup_mul, Ideal.mul_sup, h, hr, sup_bot_eq, bot_sup_eq]

variable [CharZero K]

theorem quotientOrigin_eq : quotientOrigin K =
    Ideal.span {mk K (Y K)} ⊔ Ideal.span {mk K (Z K)} := by
  rw [quotientOrigin, polynomialOrigin, Ideal.map_span, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, mk_X_zero, Ideal.span_insert_zero, Ideal.span_insert]

theorem mk_Z_four_zero : mk K (Z K)^4 = 0 := by
  calc
    _ = (mk K (Z K)^2)^2 := by ring
    _ = (-(4 * mk K (Y K)^3))^2 := by rw [mk_Z_square]
    _ = 0 := by linear_combination (16 * mk K (Y K)^2) * mk_Y_four_zero K

theorem quotientOrigin_fourth_zero : (quotientOrigin K)^4 = ⊥ := by
  let I : Ideal (Ring K) := Ideal.span {mk K (Y K)}
  let J : Ideal (Ring K) := Ideal.span {mk K (Z K)}
  have hIJ : I * J = ⊥ := by
    change Ideal.span {mk K (Y K)} * Ideal.span {mk K (Z K)} = ⊥
    rw [Ideal.span_singleton_mul_span_singleton, mk_YZ_zero, Ideal.span_singleton_zero]
  have hIJ2 : I^2 * J^2 = ⊥ := by
    rw [← mul_pow, hIJ, pow_two, Ideal.bot_mul]
  have hI : I^4 = ⊥ := by
    change Ideal.span {mk K (Y K)} ^ 4 = ⊥
    rw [Ideal.span_singleton_pow, mk_Y_four_zero, Ideal.span_singleton_zero]
  have hJ : J^4 = ⊥ := by
    change Ideal.span {mk K (Z K)} ^ 4 = ⊥
    rw [Ideal.span_singleton_pow, mk_Z_four_zero, Ideal.span_singleton_zero]
  rw [quotientOrigin_eq]
  change (I ⊔ J)^4 = ⊥
  calc
    _ = ((I ⊔ J)^2)^2 := (pow_mul _ 2 2)
    _ = (I^2 ⊔ J^2)^2 := by rw [orthogonal_sup_sq I J hIJ]
    _ = (I^2)^2 ⊔ (J^2)^2 := orthogonal_sup_sq _ _ hIJ2
    _ = ⊥ := by rw [← pow_mul, ← pow_mul, hI, hJ, sup_idem]

theorem polynomialOrigin_fourth_le_actualJacobian : (polynomialOrigin K)^4 ≤ jacobianIdeal K := by
  have hQ : ((polynomialOrigin K)^4).map (mk K) = ⊥ := by
    rw [Ideal.map_pow]
    exact quotientOrigin_fourth_zero K
  intro p hp
  have ht := Ideal.mem_map_of_mem (mk K) hp
  rw [hQ, Ideal.mem_bot] at ht
  exact (Ideal.Quotient.eq_zero_iff_mem (I := jacobianIdeal K)).mp ht

#print axioms quotientOrigin_eq
#print axioms mk_Z_four_zero
#print axioms quotientOrigin_fourth_zero
#print axioms polynomialOrigin_fourth_le_actualJacobian
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
