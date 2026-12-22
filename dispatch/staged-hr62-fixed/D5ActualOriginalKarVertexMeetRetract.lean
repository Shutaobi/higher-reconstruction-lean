import D5ActualOriginalKarFixedVertices
import D5ActualMeetFiniteStructureChartRetract
import D5ActualMeetCoefficientModuleMapAdditiveLaws

/-! The same old finite structure retract of U restricts to a finite
structure retract of each actual vertex summand. This produces the
literal local frames needed to examine each mark, without asserting a
McKay identification or its labelled ranks. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
open scoped BigOperators
universe u v
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules}
variable (D : NativeActualOriginalKarMarkedChoice U)

def nativeActualOriginalKarVertexMeetRetract {W : (independentOldRawScheme K).Opens}
    {J : Type v} [Fintype J] (F : NativeActualMeetFiniteStructureRetract U W J)
    (i : Option (Fin 5)) :
    NativeActualMeetFiniteStructureRetract (nativeActualOriginalKarVertexSummand D i) W J := by
  let k := nativeActualOriginalKarVertexInclusion D i
  let l := nativeActualOriginalKarVertexProjection D i
  let a := nativeActualMeetCoefficientModuleMap W k
  let b := nativeActualMeetCoefficientModuleMap W l
  refine ⟨fun j => a ≫ F.inclusion j, fun j => F.projection j ≫ b, ?_⟩
  calc
    (∑ j, (a ≫ F.inclusion j) ≫ (F.projection j ≫ b)) =
        a ≫ (∑ j, F.inclusion j ≫ F.projection j) ≫ b := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = a ≫ b := by rw [F.split, Category.id_comp]
    _ = nativeActualMeetCoefficientModuleMap W (k ≫ l) :=
      (nativeActualMeetCoefficientModuleMap_comp W k l).symm
    _ = _ := by
      change nativeActualMeetCoefficientModuleMap W
        (nativeActualOriginalKarVertexInclusion D i ≫ nativeActualOriginalKarVertexProjection D i) = _
      rw [nativeActualOriginalKarVertexSplit, nativeActualMeetCoefficientModuleMap_id]

theorem nativeActualOriginalKarVertex_pointwise_of_oldRetracts
    (old : ∀ x : independentOldRawScheme K,
      ∃ (W : (independentOldRawScheme K).Opens) (_ : x ∈ W) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U W (Fin n)))
    (i : Option (Fin 5)) :
    NativeActualTPointwiseSplit (nativeActualOriginalKarVertexSummand D i)
      (⊤ : (independentOldRawScheme K).Opens) := by
  apply nativeActualPointwiseSplit_of_meetRetracts
  intro x _
  obtain ⟨W, hx, n, ⟨F⟩⟩ := old x
  exact ⟨W, le_top, hx, n, ⟨nativeActualOriginalKarVertexMeetRetract D F i⟩⟩

#print axioms nativeActualOriginalKarVertexMeetRetract
#print axioms nativeActualOriginalKarVertex_pointwise_of_oldRetracts
end HigherReconstruction.D5ActualAffine
end
