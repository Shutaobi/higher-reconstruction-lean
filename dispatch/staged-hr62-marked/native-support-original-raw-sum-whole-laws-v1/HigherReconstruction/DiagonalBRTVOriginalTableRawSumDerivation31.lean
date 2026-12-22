import HigherReconstruction.DiagonalBRTVOriginalTableRawSumSignedDerivation31

/-! Exact Table Leibniz on a homogeneous outgoing morphism and a
completely arbitrary finite sum of incoming morphisms, the precise
direction required by the native Chains structure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) {A B C : S}

theorem actualTableRawSumD_mul_homogeneous_out31 {n : ℤ}
    (x : actualTableRawSum31 T B C) (hx : x ∈ actualTableRawSumGrade31 T B C n)
    (y : actualTableRawSum31 T A B) :
    actualTableRawSumD31 T A C (actualTableRawSumMul31 T x y) =
      actualTableRawSumMul31 T (actualTableRawSumD31 T B C x) y +
        twist n (actualTableRawSumMul31 T x (actualTableRawSumD31 T A B y)) := by
  change x ∈ LinearMap.range (actualTableRawSumIn31 T B C n) at hx
  obtain ⟨a,rfl⟩ := hx
  refine DirectSum.induction_on y ?_ ?_ ?_
  · by_cases h : n % 2 = 0 <;> simp [DiagonalWeights.twist,h]
  · intro m b
    exact actualTableRawSumD_mul_at31 T a b
  · intro y z hy hz
    simp only [map_add]
    rw [hy,hz]
    by_cases h : n % 2 = 0 <;> simp [DiagonalWeights.twist,h] <;> abel

#print axioms actualTableRawSumD_mul_homogeneous_out31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
