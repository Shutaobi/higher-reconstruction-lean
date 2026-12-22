import HigherReconstruction.DiagonalMoritaTable
import HigherReconstruction.HHPeriodDG

/-! Literal-degree direct sum of the actual existing table. The
chosen summand is exactly the given hom cochain degree. No
auxiliary model of Ext or alternative object universe is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open scoped DirectSum
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

abbrev actualTableRawSum31 (A B : S) := ⨁ n : ℤ, (T.hom A B).X n

def actualTableRawSumIn31 (A B : S) (n : ℤ) :
    (T.hom A B).X n →ₗ[k] actualTableRawSum31 T A B :=
  DirectSum.lof k ℤ (fun n => (T.hom A B).X n) n

def actualTableRawSumRead31 (A B : S) (n : ℤ) :
    actualTableRawSum31 T A B →ₗ[k] (T.hom A B).X n :=
  DirectSum.component k ℤ (fun n => (T.hom A B).X n) n

theorem actualTableRawSum_read_same31 (A B : S) (n : ℤ) (x : (T.hom A B).X n) :
    actualTableRawSumRead31 T A B n (actualTableRawSumIn31 T A B n x) = x :=
  DirectSum.component.lof_self k _ _

theorem actualTableRawSum_read_other31 (A B : S) {n m : ℤ}
    (h : n ≠ m) (x : (T.hom A B).X n) :
    actualTableRawSumRead31 T A B m (actualTableRawSumIn31 T A B n x) = 0 := by
  rw [actualTableRawSumRead31,actualTableRawSumIn31,DirectSum.component.of,dif_neg h]

def actualTableRawSumGrade31 (A B : S) (n : ℤ) :
    Submodule k (actualTableRawSum31 T A B) :=
  LinearMap.range (actualTableRawSumIn31 T A B n)

def actualTableRawSumGradeEquiv31 (A B : S) (n : ℤ) :
    (T.hom A B).X n ≃ₗ[k] actualTableRawSumGrade31 T A B n :=
  LinearEquiv.ofInjective (actualTableRawSumIn31 T A B n)
    ((show Function.LeftInverse (actualTableRawSumRead31 T A B n)
      (actualTableRawSumIn31 T A B n) from actualTableRawSum_read_same31 T A B n).injective)

#print axioms actualTableRawSum_read_same31
#print axioms actualTableRawSum_read_other31
#print axioms actualTableRawSumGradeEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
