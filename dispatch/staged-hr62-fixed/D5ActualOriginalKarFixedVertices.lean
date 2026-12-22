import D5ActualModuleIdempotentFixedSummand
import D5ActualOriginalKarMarkedChoice

/-! The literal six old geometric vertices give the fixed summands of
their own idempotents on the one chosen U. Orthogonality and the sum
read the actual old End, not a different collection of objects. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer Moment.Transfer.Extending
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules}
variable (D : NativeActualOriginalKarMarkedChoice U)

abbrev nativeActualOriginalKarVertexEnd (i : Option (Fin 5)) : End U := by
  letI := nativeActualOldCartanEndAlgebra U
  exact D.actualOrdinaryDiagram.E i

theorem nativeActualOriginalKarVertexEnd_idem (i : Option (Fin 5)) :
    nativeActualOriginalKarVertexEnd D i ≫ nativeActualOriginalKarVertexEnd D i =
      nativeActualOriginalKarVertexEnd D i := by
  letI := nativeActualOldCartanEndAlgebra U
  change D.actualOrdinaryDiagram.E i * D.actualOrdinaryDiagram.E i = D.actualOrdinaryDiagram.E i
  simpa only [if_pos rfl] using D.actualOrdinaryDiagram.ortho i i

theorem nativeActualOriginalKarVertexEnd_comp_ne {i j : Option (Fin 5)} (h : i ≠ j) :
    nativeActualOriginalKarVertexEnd D i ≫ nativeActualOriginalKarVertexEnd D j = 0 := by
  letI := nativeActualOldCartanEndAlgebra U
  change D.actualOrdinaryDiagram.E j * D.actualOrdinaryDiagram.E i = 0
  simpa only [if_neg (Ne.symm h)] using D.actualOrdinaryDiagram.ortho j i

abbrev nativeActualOriginalKarVertexSummand (i : Option (Fin 5)) :
    (independentOldRawScheme K).Modules :=
  nativeActualModuleFixedSummand (nativeActualOriginalKarVertexEnd D i)

abbrev nativeActualOriginalKarVertexInclusion (i : Option (Fin 5)) :
    nativeActualOriginalKarVertexSummand D i ⟶ U :=
  nativeActualModuleFixedInclusion (nativeActualOriginalKarVertexEnd D i)

abbrev nativeActualOriginalKarVertexProjection (i : Option (Fin 5)) :
    U ⟶ nativeActualOriginalKarVertexSummand D i :=
  nativeActualModuleFixedProjection (nativeActualOriginalKarVertexEnd D i)
    (nativeActualOriginalKarVertexEnd_idem D i)

theorem nativeActualOriginalKarVertexSplit (i : Option (Fin 5)) :
    nativeActualOriginalKarVertexInclusion D i ≫ nativeActualOriginalKarVertexProjection D i =
      𝟙 (nativeActualOriginalKarVertexSummand D i) :=
  nativeActualModuleFixedInclusion_split (nativeActualOriginalKarVertexEnd D i)
    (nativeActualOriginalKarVertexEnd_idem D i)

theorem nativeActualOriginalKarVertexCross {i j : Option (Fin 5)} (h : i ≠ j) :
    nativeActualOriginalKarVertexInclusion D i ≫ nativeActualOriginalKarVertexProjection D j = 0 := by
  apply (cancel_mono (nativeActualOriginalKarVertexInclusion D j)).mp
  calc
    _ = nativeActualOriginalKarVertexInclusion D i ≫ nativeActualOriginalKarVertexEnd D j := by
      rw [Category.assoc, nativeActualModuleFixedProjection_projector]
    _ = (nativeActualOriginalKarVertexInclusion D i ≫ nativeActualOriginalKarVertexEnd D i) ≫
          nativeActualOriginalKarVertexEnd D j := by
      rw [nativeActualModuleFixedInclusion_reads]
    _ = _ := by rw [Category.assoc, nativeActualOriginalKarVertexEnd_comp_ne D h, comp_zero, zero_comp]

theorem nativeActualOriginalKarVertexSum :
    (∑ i : Option (Fin 5), nativeActualOriginalKarVertexProjection D i ≫
      nativeActualOriginalKarVertexInclusion D i) = 𝟙 U := by
  have reads (i : Option (Fin 5)) :
      nativeActualOriginalKarVertexProjection D i ≫ nativeActualOriginalKarVertexInclusion D i =
        nativeActualOriginalKarVertexEnd D i :=
    nativeActualModuleFixedProjection_projector (nativeActualOriginalKarVertexEnd D i)
      (nativeActualOriginalKarVertexEnd_idem D i)
  simp only [reads]
  letI := nativeActualOldCartanEndAlgebra U
  change (∑ i : Option (Fin 5), D.actualOrdinaryDiagram.E i) = 1
  first | exact D.actualOrdinaryDiagram.one | exact D.actualOrdinaryDiagram.one.symm

#print axioms nativeActualOriginalKarVertexEnd_idem
#print axioms nativeActualOriginalKarVertexSplit
#print axioms nativeActualOriginalKarVertexCross
#print axioms nativeActualOriginalKarVertexSum
end HigherReconstruction.D5ActualAffine
end
