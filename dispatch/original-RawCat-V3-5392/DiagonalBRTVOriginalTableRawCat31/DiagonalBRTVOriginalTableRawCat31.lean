import HigherReconstruction.DiagonalBRTVOriginalTableRawSumAssociative31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumInternal31

/-! Graded additive Cat of the original table's exact raw sums. The
distinguished triangles are an explicit parameter on these same
actual labels and arrows; this does not choose or prove them. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

def actualTableRawSumDistType31 : Type (max u v) :=
  ∀ {A B C : S}, actualTableRawSum31 T A B → actualTableRawSum31 T B C →
    actualTableRawSum31 T C A → Prop

def actualTableRawSumCat31 (dist : actualTableRawSumDistType31 T) :
    HigherReconstruction.Periodic.Cat.{u} S where
  Hom A B := actualTableRawSum31 T A B
  add _ _ := inferInstance
  W A B n := (actualTableRawSumGrade31 T A B n).toAddSubgroup
  one A := actualTableRawSumId31 T A
  mul a b := actualTableRawSumMul31 T b a
  one_mul a := actualTableRawSumMul_rightUnit31 T a
  mul_one a := actualTableRawSumMul_leftUnit31 T a
  assoc a b c := (actualTableRawSumMul_assoc31 T c b a).symm
  add_mul a a' b := map_add (actualTableRawSumMul31 T b) a a'
  mul_add a b b' := congrArg (fun f => f a) (map_add (actualTableRawSumMul31 T) b b')
  one_mem A := ⟨T.id A,rfl⟩
  mul_mem {_ _ _ _ _ a b} ha hb := actualTableRawSumMul_catGrade31 T b a hb ha
  Dist := dist

def actualTableRawSumCatEnriched31 (dist : actualTableRawSumDistType31 T) :
    HigherReconstruction.Periodic.Cat.Enriched k (actualTableRawSumCat31 T dist) where
  scalar A B := (inferInstance : Module k (actualTableRawSum31 T A B))
  weight {A B n} r {_} h := Submodule.smul_mem (actualTableRawSumGrade31 T A B n) r h
  smul_left {X Y Z} r a b := by
    let a' : actualTableRawSum31 T X Y := a
    let b' : actualTableRawSum31 T Y Z := b
    exact map_smul (actualTableRawSumMul31 T b') r a'
  smul_right {X Y Z} r a b := by
    let a' : actualTableRawSum31 T X Y := a
    let b' : actualTableRawSum31 T Y Z := b
    let M : actualTableRawSum31 T Y Z →ₗ[k]
        (actualTableRawSum31 T X Y →ₗ[k] actualTableRawSum31 T X Z) := actualTableRawSumMul31 T
    exact congrArg (fun f : actualTableRawSum31 T X Y →ₗ[k] actualTableRawSum31 T X Z => f a')
      (map_smul M r b')

theorem actualTableRawSumCat_space31 (dist : actualTableRawSumDistType31 T)
    (A B : S) (n : ℤ) :
    letI := actualTableRawSumCatEnriched31 T dist
    (actualTableRawSumCat31 T dist).space k A B n = actualTableRawSumGrade31 T A B n := by
  exact rfl

#print axioms actualTableRawSumCat31
#print axioms actualTableRawSumCatEnriched31
#print axioms actualTableRawSumCat_space31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
