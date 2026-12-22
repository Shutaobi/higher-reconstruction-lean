import D5ActualCentralMcKayD5UpperGeneratorSubstitutions

/-! The signed coordinate swap on the original upper formal ring.
The power acquiring a minus sign before the swap is the false axis. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X monomial)
open scoped BigOperators
universe u

def originalD5UpperSwapIndex (n : Bool →₀ ℕ) : Bool →₀ ℕ :=
  Finsupp.single false (n true) + Finsupp.single true (n false)

theorem originalD5UpperSwapIndex_first (n : Bool →₀ ℕ) :
    originalD5UpperSwapIndex n false = n true := by
  simp [originalD5UpperSwapIndex]

theorem originalD5UpperSwapIndex_second (n : Bool →₀ ℕ) :
    originalD5UpperSwapIndex n true = n false := by
  simp [originalD5UpperSwapIndex]

theorem originalD5UpperSwapIndex_involutive : Function.Involutive originalD5UpperSwapIndex := by
  intro n
  apply Finsupp.ext
  intro b
  cases b
  · rw [originalD5UpperSwapIndex_first, originalD5UpperSwapIndex_second]
  · rw [originalD5UpperSwapIndex_second, originalD5UpperSwapIndex_first]

variable (K : Type u) [Field K]

private theorem originalD5Upper_monomial_one (n : Bool →₀ ℕ) :
    monomial n (1 : K) = (X false : D5McKayUpperRing K) ^ (n false) * X true ^ (n true) := by
  have hs : (Finset.univ : Finset Bool) = {false, true} := by decide
  have ht : false ∉ ({true} : Finset Bool) := by decide
  rw [MvPowerSeries.monomial_one_eq]
  calc
    _ = ∏ b : Bool, (X b : D5McKayUpperRing K) ^ (n b) :=
      Finsupp.prod_fintype n _ (fun _ => pow_zero _)
    _ = _ := by simp only [hs, Finset.prod_insert ht, Finset.prod_singleton]

theorem originalD5UpperReflection_signedMonomial (n : Bool →₀ ℕ) :
    originalD5UpperReflection K (monomial n (1 : K)) =
      monomial (originalD5UpperSwapIndex n) ((-1 : K) ^ (n false)) := by
  let a : D5McKayUpperRing K := X false
  let b : D5McKayUpperRing K := X true
  have hm : monomial n (1 : K) = a ^ (n false) * b ^ (n true) :=
    originalD5Upper_monomial_one K n
  have hs : monomial (originalD5UpperSwapIndex n) (1 : K) =
      a ^ (n true) * b ^ (n false) := by
    simpa only [originalD5UpperSwapIndex_first, originalD5UpperSwapIndex_second] using
      (originalD5Upper_monomial_one K (originalD5UpperSwapIndex n))
  have ha : originalD5UpperReflection K a = -b := originalD5UpperReflection_first K
  have hb : originalD5UpperReflection K b = a := originalD5UpperReflection_second K
  have hneg : (-b) ^ (n false) = (C ((-1 : K) ^ (n false)) : D5McKayUpperRing K) * b ^ (n false) := by
    rw [map_pow, ← mul_pow, map_neg, map_one, neg_one_mul]
  rw [hm, map_mul, map_pow, map_pow, ha, hb, hneg]
  calc
    _ = C ((-1 : K) ^ (n false)) * (a ^ (n true) * b ^ (n false)) := by ac_rfl
    _ = _ := by
      rw [← hs, ← MvPowerSeries.smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one]

#print axioms originalD5UpperSwapIndex_involutive
#print axioms originalD5UpperReflection_signedMonomial
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
