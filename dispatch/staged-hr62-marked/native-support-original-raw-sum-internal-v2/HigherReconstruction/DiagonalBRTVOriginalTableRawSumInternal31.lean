import HigherReconstruction.DiagonalBRTVOriginalTableRawDirectSum31

/-! The exact original degree ranges are internal: assemble a family
of actual grade range elements by inclusion, with an inverse on the
same original degree summands. No grade is replaced or completed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open scoped DirectSum
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

abbrev actualTableRawSumGradeCarrier31 (A B : S) :=
  ⨁ n : ℤ, ↥(actualTableRawSumGrade31 T A B n)

private def actualTableRawSumGradeCarrierIn31 (A B : S) (n : ℤ) :
    actualTableRawSumGrade31 T A B n →ₗ[k] actualTableRawSumGradeCarrier31 T A B :=
  DirectSum.lof k ℤ (fun n => ↥(actualTableRawSumGrade31 T A B n)) n

def actualTableRawSumGradeSplit31 (A B : S) :
    actualTableRawSum31 T A B →ₗ[k] actualTableRawSumGradeCarrier31 T A B :=
  DirectSum.toModule k ℤ (actualTableRawSumGradeCarrier31 T A B) (fun n =>
    (actualTableRawSumGradeCarrierIn31 T A B n).comp
      (actualTableRawSumGradeEquiv31 T A B n).toLinearMap)

theorem actualTableRawSumGradeSplit_at31 (A B : S) (n : ℤ) (x : (T.hom A B).X n) :
    actualTableRawSumGradeSplit31 T A B (actualTableRawSumIn31 T A B n x) =
      actualTableRawSumGradeCarrierIn31 T A B n (actualTableRawSumGradeEquiv31 T A B n x) := by
  rw [actualTableRawSumGradeSplit31,actualTableRawSumIn31,DirectSum.toModule_lof,
    LinearMap.comp_apply]
  rfl

private theorem actualTableRawSumGradeAssemble_at31 (A B : S) (n : ℤ)
    (x : actualTableRawSumGrade31 T A B n) :
    DirectSum.coeLinearMap (actualTableRawSumGrade31 T A B)
      (actualTableRawSumGradeCarrierIn31 T A B n x) = x.val :=
  DirectSum.coeLinearMap_of (actualTableRawSumGrade31 T A B) n x

theorem actualTableRawSumGradeSplit_leftInverse31 (A B : S) :
    Function.LeftInverse (actualTableRawSumGradeSplit31 T A B)
      (DirectSum.coeLinearMap (actualTableRawSumGrade31 T A B)) := by
  let L := actualTableRawSumGradeSplit31 T A B
  let G := DirectSum.coeLinearMap (actualTableRawSumGrade31 T A B)
  have eq : L.comp G = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (actualTableRawSumGradeEquiv31 T A B n).surjective z
    let a := actualTableRawSumGradeEquiv31 T A B n x
    change L (G (actualTableRawSumGradeCarrierIn31 T A B n a)) =
      actualTableRawSumGradeCarrierIn31 T A B n a
    have e : G (actualTableRawSumGradeCarrierIn31 T A B n a) =
        actualTableRawSumIn31 T A B n x := actualTableRawSumGradeAssemble_at31 T A B n a
    exact (congrArg L e).trans (actualTableRawSumGradeSplit_at31 T A B n x)
  intro z
  exact DFunLike.congr_fun eq z

theorem actualTableRawSumGradeSplit_rightInverse31 (A B : S) :
    Function.LeftInverse (DirectSum.coeLinearMap (actualTableRawSumGrade31 T A B))
      (actualTableRawSumGradeSplit31 T A B) := by
  let L := actualTableRawSumGradeSplit31 T A B
  let G := DirectSum.coeLinearMap (actualTableRawSumGrade31 T A B)
  have eq : G.comp L = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    change G (L (actualTableRawSumIn31 T A B n x)) = actualTableRawSumIn31 T A B n x
    let a := actualTableRawSumGradeEquiv31 T A B n x
    exact (congrArg G (actualTableRawSumGradeSplit_at31 T A B n x)).trans
      (actualTableRawSumGradeAssemble_at31 T A B n a)
  intro x
  exact DFunLike.congr_fun eq x

theorem actualTableRawSumGrade_internal31 (A B : S) :
    DirectSum.IsInternal (actualTableRawSumGrade31 T A B) :=
  ⟨(actualTableRawSumGradeSplit_leftInverse31 T A B).injective,
    (actualTableRawSumGradeSplit_rightInverse31 T A B).surjective⟩

#print axioms actualTableRawSumGradeSplit_at31
#print axioms actualTableRawSumGradeSplit_leftInverse31
#print axioms actualTableRawSumGradeSplit_rightInverse31
#print axioms actualTableRawSumGrade_internal31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
