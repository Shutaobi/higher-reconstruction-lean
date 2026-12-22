import HigherReconstruction.DiagonalBRTVOriginalTableRawDirectSum31

/-! Lift the original table differential, preserving the exact
degree shift and square-zero law for arbitrary finite sums. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

def actualTableRawSumD31 (A B : S) :
    actualTableRawSum31 T A B →ₗ[k] actualTableRawSum31 T A B :=
  DirectSum.toModule k ℤ (actualTableRawSum31 T A B)
    (fun n => (actualTableRawSumIn31 T A B (n+1)).comp ((T.hom A B).d n))

theorem actualTableRawSumD_at31 (A B : S) (n : ℤ) (x : (T.hom A B).X n) :
    actualTableRawSumD31 T A B (actualTableRawSumIn31 T A B n x) =
      actualTableRawSumIn31 T A B (n+1) ((T.hom A B).d n x) := by
  rw [actualTableRawSumD31,actualTableRawSumIn31,DirectSum.toModule_lof,LinearMap.comp_apply]

theorem actualTableRawSumD_shift31 (A B : S) (n : ℤ) (x : actualTableRawSum31 T A B)
    (hx : x ∈ actualTableRawSumGrade31 T A B n) :
    actualTableRawSumD31 T A B x ∈ actualTableRawSumGrade31 T A B (n+1) := by
  change x ∈ LinearMap.range (actualTableRawSumIn31 T A B n) at hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨(T.hom A B).d n y,(actualTableRawSumD_at31 T A B n y).symm⟩

theorem actualTableRawSumD_square31 (A B : S) (x : actualTableRawSum31 T A B) :
    actualTableRawSumD31 T A B (actualTableRawSumD31 T A B x) = 0 := by
  let d := actualTableRawSumD31 T A B
  have e : d.comp d = (0 : actualTableRawSum31 T A B →ₗ[k] actualTableRawSum31 T A B) := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro y
    change actualTableRawSumD31 T A B
      (actualTableRawSumD31 T A B (actualTableRawSumIn31 T A B n y)) = 0
    rw [actualTableRawSumD_at31,actualTableRawSumD_at31,(T.hom A B).dd,map_zero]
  exact DFunLike.congr_fun e x

#print axioms actualTableRawSumD_at31
#print axioms actualTableRawSumD_shift31
#print axioms actualTableRawSumD_square31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
