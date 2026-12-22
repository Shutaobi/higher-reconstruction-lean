import HigherReconstruction.DiagonalBRTVActualTableRawEndRing31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDerivation31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumInternal31
import HigherReconstruction.HHCOSInput
import HigherReconstruction.HHBarCharBiModule

/-! Actual untruncated endomorphism dg algebra of a table label. Its
product, differential and all representative reads are those of the
existing raw direct sum. This is not an enhanced quotient/category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV

open PointRecovery.Morita HHPrimitive.COS
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) (A : S)

def actualTableRawEndDG31 : AlgebraDG k :=
  letI := actualTableRawEndRing31 T A
  letI := actualTableRawEndAlgebra31 T A
  { T := actualTableRawSum31 T A A
    W := actualTableRawSumGrade31 T A A
    d := actualTableRawSumD31 T A A
    valid := {
      grading := actualTableRawSumGrade_internal31 T A A
      unit := ⟨T.id A,rfl⟩
      product := by
        intro i j x y hx hy
        have q := actualTableRawSumMul_catGrade31 T x y hx hy
        rw [add_comm j i] at q
        exact q
      shift := fun h => actualTableRawSumD_shift31 T A A _ _ h
      square := actualTableRawSumD_square31 T A A
      leibniz := by
        intro i x hx y
        have p := actualTableRawSumD_mul_homogeneous_out31 T x hx y
        rw [DiagonalBar.twist_as_sign (k:=k)] at p
        exact p } }

def actualTableRawEndIn31 (n : ℤ) : (T.hom A A).X n →ₗ[k] (actualTableRawEndDG31 T A).T :=
  actualTableRawSumIn31 T A A n

theorem actualTableRawEndIn_grade31 (n : ℤ) (x : (T.hom A A).X n) :
    actualTableRawEndIn31 T A n x ∈ (actualTableRawEndDG31 T A).W n :=
  ⟨x,rfl⟩

theorem actualTableRawEndIn_d31 (n : ℤ) (x : (T.hom A A).X n) :
    (actualTableRawEndDG31 T A).d (actualTableRawEndIn31 T A n x) =
      actualTableRawEndIn31 T A (n+1) ((T.hom A A).d n x) :=
  actualTableRawSumD_at31 T A A n x

theorem actualTableRawEndIn_mul31 {i j n : ℤ} (e : i+j=n)
    (x : (T.hom A A).X i) (y : (T.hom A A).X j) :
    actualTableRawEndIn31 T A i x * actualTableRawEndIn31 T A j y =
      actualTableRawEndIn31 T A n (T.m e x y) :=
  actualTableRawSumMul_at_to31 T e x y

theorem actualTableRawEndIn_one31 :
    actualTableRawEndIn31 T A 0 (T.id A) = (1 : (actualTableRawEndDG31 T A).T) := rfl

#print axioms actualTableRawEndDG31
#print axioms actualTableRawEndIn_grade31
#print axioms actualTableRawEndIn_d31
#print axioms actualTableRawEndIn_mul31
#print axioms actualTableRawEndIn_one31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
