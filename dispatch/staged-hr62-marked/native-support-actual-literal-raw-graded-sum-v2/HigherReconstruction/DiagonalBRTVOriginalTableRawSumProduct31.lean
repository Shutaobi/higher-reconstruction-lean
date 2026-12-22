import HigherReconstruction.DiagonalBRTVOriginalTableRawDirectSum31

/-! Actual original table composition extended bilinearly from its
degree pieces, with the table's outgoing-first order. The signed Cat
consumer must reverse arguments, not shuffle these degrees silently. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) {A B C : S}

private def tableRawSumFixedOut31 (n : ℤ) (x : (T.hom B C).X n) :
    actualTableRawSum31 T A B →ₗ[k] actualTableRawSum31 T A C :=
  DirectSum.toModule k ℤ (actualTableRawSum31 T A C)
    (fun m => (actualTableRawSumIn31 T A C (n+m)).comp (T.m rfl x))

private theorem tableRawSumFixedOut_at31 {n m : ℤ}
    (x : (T.hom B C).X n) (y : (T.hom A B).X m) :
    tableRawSumFixedOut31 T n x (actualTableRawSumIn31 T A B m y) =
      actualTableRawSumIn31 T A C (n+m) (T.m rfl x y) := by
  rw [tableRawSumFixedOut31,actualTableRawSumIn31,DirectSum.toModule_lof,LinearMap.comp_apply]

private def tableRawSumFixedOutLin31 (n : ℤ) :
    (T.hom B C).X n →ₗ[k] (actualTableRawSum31 T A B →ₗ[k] actualTableRawSum31 T A C) where
  toFun := tableRawSumFixedOut31 T n
  map_add' x y := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro z
    change tableRawSumFixedOut31 T n (x+y) (actualTableRawSumIn31 T A B m z) =
      tableRawSumFixedOut31 T n x (actualTableRawSumIn31 T A B m z) +
        tableRawSumFixedOut31 T n y (actualTableRawSumIn31 T A B m z)
    simp only [tableRawSumFixedOut_at31,map_add,LinearMap.add_apply]
  map_smul' r x := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro z
    change tableRawSumFixedOut31 T n (r • x) (actualTableRawSumIn31 T A B m z) =
      r • tableRawSumFixedOut31 T n x (actualTableRawSumIn31 T A B m z)
    simp only [tableRawSumFixedOut_at31,map_smul,LinearMap.smul_apply]

def actualTableRawSumMul31 :
    actualTableRawSum31 T B C →ₗ[k]
      (actualTableRawSum31 T A B →ₗ[k] actualTableRawSum31 T A C) :=
  DirectSum.toModule k ℤ (actualTableRawSum31 T A B →ₗ[k] actualTableRawSum31 T A C)
    (tableRawSumFixedOutLin31 T)

theorem actualTableRawSumMul_at31 {n m : ℤ}
    (x : (T.hom B C).X n) (y : (T.hom A B).X m) :
    actualTableRawSumMul31 T (actualTableRawSumIn31 T B C n x)
      (actualTableRawSumIn31 T A B m y) =
        actualTableRawSumIn31 T A C (n+m) (T.m rfl x y) := by
  simpa only [actualTableRawSumMul31,actualTableRawSumIn31,DirectSum.toModule_lof] using
    tableRawSumFixedOut_at31 T x y

#print axioms actualTableRawSumMul31
#print axioms actualTableRawSumMul_at31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
