import D5ActualCentralMcKayD5UpperKernelProductFactors
import D5ActualCentralMcKayD5UpperReflectionSixPair

/-! Isolate the leading left monomial of the same original kernel
product. Every term of the actual remainder is divisible by six more
powers of the original upper b variable. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X monomial)
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K
local notation "T" => originalD5UpperOrbitT K
local notation "A" => originalD5UpperOrbitA K
local notation "B" => originalD5UpperOrbitB K

private theorem originalD5UpperPairFactors_add_multiple (a b : U) (p k : ℕ) :
    ∃ c : U, (a - b) ^ p * (a + b) ^ k = a ^ (p + k) + b * c := by
  let I : Ideal U := Ideal.span {b}
  let φ : U →+* U ⧸ I := Ideal.Quotient.mk I
  have hb : φ b = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton b))
  have hq : φ ((a - b) ^ p * (a + b) ^ k - a ^ (p + k)) = 0 := by
    simp only [map_sub, map_mul, map_add, map_pow, hb, sub_zero, add_zero, pow_add, sub_self]
  have hI : (a - b) ^ p * (a + b) ^ k - a ^ (p + k) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hd : b ∣ (a - b) ^ p * (a + b) ^ k - a ^ (p + k) := Ideal.mem_span_singleton.mp hI
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  calc
    _ = ((a - b) ^ p * (a + b) ^ k - a ^ (p + k)) + a ^ (p + k) := (sub_add_cancel _ _).symm
    _ = _ := by rw [hc, add_comm]

def originalD5McKayUpperKernelLeadExponent (d : Chart.Axis →₀ ℕ) : Bool →₀ ℕ :=
  originalD5UpperSixLeftExponent (2 * d Chart.Axis.u + d Chart.Axis.x)
    (d Chart.Axis.x + d Chart.Axis.z)

theorem originalD5McKayUpperKernelProduct_leadingTail (i : K) (d : Chart.Axis →₀ ℕ) :
    ∃ v : U, originalD5McKayUpperKernelProduct K i d =
      monomial (originalD5McKayUpperKernelLeadExponent d) (originalD5McKayUpperKernelScale K i d) +
        (X true : U) ^ (2 * d Chart.Axis.u + d Chart.Axis.x + 6) * v := by
  let m := 2 * d Chart.Axis.u + d Chart.Axis.x
  let k := d Chart.Axis.x + d Chart.Axis.z
  let c := originalD5McKayUpperKernelScale K i d
  obtain ⟨v, hv⟩ := originalD5UpperPairFactors_add_multiple K A B (d Chart.Axis.x) (d Chart.Axis.z)
  let tail : U := (C c : U) * (X false : U) ^ m * v
  have hT : T ^ m = (X false : U) ^ m * (X true : U) ^ m := mul_pow _ _ _
  have hmon : monomial (originalD5McKayUpperKernelLeadExponent d) (1 : K) = T ^ m * A ^ k :=
    originalD5UpperSixLeft_monomial K m k
  have hmain : (C c : U) * (T ^ m * A ^ k) = monomial (originalD5McKayUpperKernelLeadExponent d) c := by
    rw [← hmon]
    exact (MvPowerSeries.monomial_mul_monomial (0 : Bool →₀ ℕ)
      (originalD5McKayUpperKernelLeadExponent d) c (1 : K)).trans (by rw [zero_add, mul_one])
  refine ⟨tail, ?_⟩
  calc
    _ = (C c : U) * T ^ m * ((A - B) ^ d Chart.Axis.x * (A + B) ^ d Chart.Axis.z) :=
      originalD5McKayUpperKernelProduct_factored K i d
    _ = (C c : U) * (T ^ m * A ^ k) + (X true : U) ^ (m + 6) * tail := by
      rw [hv, hT, pow_add (X true : U) m 6]
      simp only [tail, originalD5UpperOrbitB]
      ring
    _ = _ := by rw [hmain]

#print axioms originalD5McKayUpperKernelProduct_leadingTail
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
