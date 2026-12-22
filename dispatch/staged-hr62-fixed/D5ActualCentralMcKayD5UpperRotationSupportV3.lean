import D5ActualCentralMcKayD5UpperGeneratorSubstitutions
import Mathlib.GroupTheory.OrderOfElement

/-! Coefficient support of the literal order-six rotation on the same
formal upper ring as the original central map. No fixed-ring image,
completed range, or classification of MCM modules is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (X)
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def originalD5UpperRotationScales (z w : K) : Bool → K
  | false => z
  | true => w

private theorem originalD5UpperRotation_asRescale (z w : K) (f : D5McKayUpperRing K) :
    originalD5UpperRotation K z w f =
      MvPowerSeries.rescale (originalD5UpperRotationScales K z w) f := by
  rw [originalD5UpperRotation, MvPowerSeries.substAlgHom_apply, MvPowerSeries.rescale_eq_subst]
  refine congrArg (fun g : Bool → D5McKayUpperRing K => MvPowerSeries.subst g f) ?_
  funext b
  cases b
  · exact (MvPowerSeries.smul_eq_C_mul (X false : D5McKayUpperRing K) z).symm
  · exact (MvPowerSeries.smul_eq_C_mul (X true : D5McKayUpperRing K) w).symm

theorem originalD5UpperRotation_coeff (z w : K) (f : D5McKayUpperRing K)
    (n : Bool →₀ ℕ) :
    MvPowerSeries.coeff (R := K) n (originalD5UpperRotation K z w f) =
      (z ^ (n false) * w ^ (n true)) * MvPowerSeries.coeff (R := K) n f := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  have hne : false ∉ ({true} : Finset Bool) := by decide
  have hw : (n.prod fun b m => originalD5UpperRotationScales K z w b ^ m) =
      z ^ (n false) * w ^ (n true) := by
    calc
      _ = ∏ b : Bool, originalD5UpperRotationScales K z w b ^ (n b) :=
        Finsupp.prod_fintype n _ (fun _ => pow_zero _)
      _ = _ := by
        simp only [huniv, Finset.prod_insert hne, Finset.prod_singleton,
          originalD5UpperRotationScales]
  rw [originalD5UpperRotation_asRescale, MvPowerSeries.coeff_rescale, hw]

theorem originalD5UpperRotation_nonzeroCoeff_modEq (z : K) (hord : orderOf z = 6)
    (f : D5McKayUpperRing K) (hf : originalD5UpperRotation K z z⁻¹ f = f)
    (n : Bool →₀ ℕ) (hn : MvPowerSeries.coeff (R := K) n f ≠ 0) : Nat.ModEq 6 (n false) (n true) := by
  have hpow6 : z ^ 6 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hz : z ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : (6 : ℕ) ≠ 0)] at hpow6
    exact zero_ne_one hpow6
  have hc : (z ^ (n false) * (z⁻¹) ^ (n true)) * MvPowerSeries.coeff (R := K) n f =
      MvPowerSeries.coeff (R := K) n f :=
    (originalD5UpperRotation_coeff K z z⁻¹ f n).symm.trans
      (congrArg (fun g : D5McKayUpperRing K => MvPowerSeries.coeff (R := K) n g) hf)
  have hunit : z ^ (n false) * (z⁻¹) ^ (n true) = 1 := by
    apply mul_right_cancel₀ hn
    simpa only [one_mul] using hc
  have hinv : (z⁻¹) ^ (n true) * z ^ (n true) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  have hpow : z ^ (n false) = z ^ (n true) := calc
    _ = (z ^ (n false) * (z⁻¹) ^ (n true)) * z ^ (n true) := by
      rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [hunit, one_mul]
  have hfin : IsOfFinOrder z :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hpow6⟩
  simpa only [hord] using (hfin.pow_eq_pow_iff_modEq.mp hpow)

#print axioms originalD5UpperRotation_coeff
#print axioms originalD5UpperRotation_nonzeroCoeff_modEq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
