import D5GeoActualCartanFamilyCritical
import D5GeoActualCartanFamilyMirrorProduct

/-! The zero-root case for the split literal D5 Cartan family. Two
zero coordinates leave three factors, so the necessary square root
is their product, without any algebraic closure hypothesis. -/
open Polynomial
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

private theorem cartanSquare_zero {a : K} (h : a^2 = 0) : a = 0 := by
  rw [pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

theorem actualFamilyF_zero_doubleRoot_two_zero_coordinates (b : Vec K)
    (hF : (familyF b).eval 0 = 0) (hD : (familyF b).derivative.eval 0 = 0) :
    ∃ i j : Index, i ≠ j ∧ b i = 0 ∧ b j = 0 := by
  classical
  rw [actualFamilyF_eval_product, Finset.prod_eq_zero_iff] at hF
  obtain ⟨i, _, hi⟩ := hF
  have hi₂ : b i ^ 2 = 0 := (sub_eq_zero.mp hi).symm
  have hD' : (familyF b).derivative.eval (b i ^ 2) = 0 := by rw [hi₂, hD]
  rw [actualFamilyF_derivative_at_factor, Finset.prod_eq_zero_iff] at hD'
  obtain ⟨j, hj, hji⟩ := hD'
  have hj₂ : b j ^ 2 = 0 := (sub_eq_zero.mp hji).symm.trans hi₂
  exact ⟨i, j, (Finset.mem_erase.mp hj).1.symm, cartanSquare_zero hi₂, cartanSquare_zero hj₂⟩

theorem actualFamilyG_derivative_zero_read_two_zero_coordinates (b : Vec K)
    (i j : Index) (hij : i ≠ j) (hi : b i = 0) (hj : b j = 0) :
    (familyG b).derivative.eval 0 = -(∏ k ∈ (Finset.univ.erase i).erase j, b k)^2 := by
  classical
  let S : Finset Index := (Finset.univ.erase i).erase j
  let R : Polynomial K := ∏ k ∈ S, (X - C (b k ^ 2))
  have hji : j ∈ (Finset.univ : Finset Index).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = 3 := by
    calc
      S.card = (Finset.univ : Finset Index).card - 1 - 1 := by
        change ((Finset.univ.erase i).erase j : Finset Index).card = _
        rw [Finset.card_erase_of_mem hji, Finset.card_erase_of_mem (Finset.mem_univ i)]
      _ = 3 := by simp [Index]
  have hF : familyF b = X^2 * R := by
    unfold familyF
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hji]
    change (X - C (b i ^ 2)) * ((X - C (b j ^ 2)) * R) = _
    simp [hi, hj, pow_two, mul_assoc]
  have hF0 : (familyF b).eval 0 = 0 := by rw [hF]; simp
  have hG : familyG b = X * R := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : Polynomial K) ≠ 0)
    calc
      X * familyG b = familyF b - C ((familyF b).eval 0) := family_relation b
      _ = X ^ 2 * R := by rw [hF0, map_zero, sub_zero, hF]
      _ = X * (X * R) := by rw [pow_two, mul_assoc]
  change (familyG b).derivative.eval 0 = -(∏ k ∈ S, b k)^2
  calc
    _ = R.eval 0 := by
      rw [hG]
      simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero]
    _ = ∏ k ∈ S, ((-1 : K) * b k ^ 2) := by
      change (∏ k ∈ S, (X - C (b k ^ 2))).eval 0 = _
      simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub, neg_one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_pow]
      ring

theorem actualFamilyCriticalPoint_at_zero_root_split (b : Vec K)
    (hF : (familyF b).eval 0 = 0) (hD : (familyF b).derivative.eval 0 = 0) :
    ∃ z : K, ActualFamilyCriticalPoint b 0 0 z := by
  obtain ⟨i, j, hij, hi, hj⟩ := actualFamilyF_zero_doubleRoot_two_zero_coordinates b hF hD
  apply actualFamilyCriticalPoint_at_zero_root b hF hD
  refine ⟨∏ k ∈ (Finset.univ.erase i).erase j, b k, ?_⟩
  rw [actualFamilyG_derivative_zero_read_two_zero_coordinates b i j hij hi hj, neg_neg]

variable [CharZero K]

theorem actualFamilyCriticalPoint_exists_iff_doubleRoot_split (b : Vec K) :
    (∃ x y z, ActualFamilyCriticalPoint b x y z) ↔
      ∃ y : K, (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0 := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨y, actualFamilyCriticalPoint_doubleRoot h⟩
  · rintro ⟨y, hF, hD⟩
    by_cases hy : y = 0
    · subst y
      obtain ⟨z, hz⟩ := actualFamilyCriticalPoint_at_zero_root_split b hF hD
      exact ⟨0, 0, z, hz⟩
    · exact ⟨0, y, -(orbitProduct b) / y, actualFamilyCriticalPoint_at_nonzero_root b y hy hF hD⟩

theorem actualFamilyCriticalPoint_exists_iff_mirror_split (b : Vec K) :
    (∃ x y z, ActualFamilyCriticalPoint b x y z) ↔ Mirror b :=
  (actualFamilyCriticalPoint_exists_iff_doubleRoot_split b).trans (actualFamilyF_common_root_iff_mirror b)

#print axioms actualFamilyF_zero_doubleRoot_two_zero_coordinates
#print axioms actualFamilyG_derivative_zero_read_two_zero_coordinates
#print axioms actualFamilyCriticalPoint_at_zero_root_split
#print axioms actualFamilyCriticalPoint_exists_iff_doubleRoot_split
#print axioms actualFamilyCriticalPoint_exists_iff_mirror_split
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
