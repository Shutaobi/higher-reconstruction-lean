import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDegreeRules31

/-! The two explicit terms of the original Table Leibniz identity,
embedded in the actual direct sum with the original outgoing-degree
twist. No sign conversion by H⁰, where signs disappear. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) {A B C : S}

private theorem actualTableRawSumIn_twist31 {n : ℤ} (r : ℤ) (z : (T.hom A C).X n) :
    actualTableRawSumIn31 T A C n (twist r z) =
      twist r (actualTableRawSumIn31 T A C n z) := by
  by_cases h : r % 2 = 0 <;> simp [DiagonalWeights.twist,h]

theorem actualTableRawSumD_mul_at31 {n m : ℤ}
    (x : (T.hom B C).X n) (y : (T.hom A B).X m) :
    actualTableRawSumD31 T A C
      (actualTableRawSumMul31 T (actualTableRawSumIn31 T B C n x)
        (actualTableRawSumIn31 T A B m y)) =
      actualTableRawSumMul31 T
        (actualTableRawSumD31 T B C (actualTableRawSumIn31 T B C n x))
        (actualTableRawSumIn31 T A B m y) +
      twist n (actualTableRawSumMul31 T
        (actualTableRawSumIn31 T B C n x)
        (actualTableRawSumD31 T A B (actualTableRawSumIn31 T A B m y))) := by
  have e₁ : n+1+m=n+m+1 := by omega
  have e₂ : n+(m+1)=n+m+1 := by omega
  rw [actualTableRawSumMul_at31 T x y,actualTableRawSumD_at31 T A C, T.leibniz rfl x y]
  rw [actualTableRawSumD_at31 T B C,actualTableRawSumD_at31 T A B]
  rw [actualTableRawSumMul_at_to31 T e₁,actualTableRawSumMul_at_to31 T e₂]
  rw [map_add,actualTableRawSumIn_twist31]

#print axioms actualTableRawSumD_mul_at31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
