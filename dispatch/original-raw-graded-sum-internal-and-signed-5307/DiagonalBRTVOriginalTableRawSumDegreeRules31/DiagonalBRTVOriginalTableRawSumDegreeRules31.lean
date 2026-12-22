import HigherReconstruction.DiagonalBRTVOriginalTableRawSumProduct31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDifferential31

/-! Native table composition at any explicitly identified total degree.
This is the transported actual multiplication, not an added law.
Unit and degree products are formulated on the same raw sum. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) {A B C : S}

theorem actualTableRawSumMul_at_to31 {n m q : ℤ} (e : n+m=q)
    (x : (T.hom B C).X n) (y : (T.hom A B).X m) :
    actualTableRawSumMul31 T (actualTableRawSumIn31 T B C n x)
      (actualTableRawSumIn31 T A B m y) =
        actualTableRawSumIn31 T A C q (T.m e x y) := by
  cases e
  exact actualTableRawSumMul_at31 T x y

theorem actualTableRawSumMul_catGrade31 {n m : ℤ}
    (x : actualTableRawSum31 T B C) (y : actualTableRawSum31 T A B)
    (hx : x ∈ actualTableRawSumGrade31 T B C n) (hy : y ∈ actualTableRawSumGrade31 T A B m) :
    actualTableRawSumMul31 T x y ∈ actualTableRawSumGrade31 T A C (m+n) := by
  change x ∈ LinearMap.range (actualTableRawSumIn31 T B C n) at hx
  change y ∈ LinearMap.range (actualTableRawSumIn31 T A B m) at hy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨T.m (add_comm n m) a b,(actualTableRawSumMul_at_to31 T (add_comm n m) a b).symm⟩

def actualTableRawSumId31 (A : S) : actualTableRawSum31 T A A :=
  actualTableRawSumIn31 T A A 0 (T.id A)

theorem actualTableRawSumId_closed31 (A : S) :
    actualTableRawSumD31 T A A (actualTableRawSumId31 T A) = 0 := by
  rw [actualTableRawSumId31,actualTableRawSumD_at31,T.closed,map_zero]

theorem actualTableRawSumMul_unit_at31 {n : ℤ} (x : (T.hom A B).X n) :
    actualTableRawSumMul31 T (actualTableRawSumId31 T B) (actualTableRawSumIn31 T A B n x) =
        actualTableRawSumIn31 T A B n x ∧
    actualTableRawSumMul31 T (actualTableRawSumIn31 T A B n x) (actualTableRawSumId31 T A) =
        actualTableRawSumIn31 T A B n x :=
  ⟨(actualTableRawSumMul_at_to31 T (zero_add n) (T.id B) x).trans
      (congrArg (actualTableRawSumIn31 T A B n) (T.unit x).1),
    (actualTableRawSumMul_at_to31 T (add_zero n) x (T.id A)).trans
      (congrArg (actualTableRawSumIn31 T A B n) (T.unit x).2)⟩

#print axioms actualTableRawSumMul_at_to31
#print axioms actualTableRawSumMul_catGrade31
#print axioms actualTableRawSumId_closed31
#print axioms actualTableRawSumMul_unit_at31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
