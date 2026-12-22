import D5ActualMarkedStructureFixedSummand
import D5ActualOriginalKarMarkedChoice

/-! The original extending vertex of the literal old Cartan diagram
has the specified structure sheaf as its fixed object, with the
specified marked inclusion. The named old chosen diagram is not
constructed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer Moment.Transfer.Extending
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules}

abbrev nativeActualOriginalKarExtendingIdempotent (D : NativeActualOriginalKarMarkedChoice U) :
    End U := by
  letI := nativeActualOldCartanEndAlgebra U
  exact D.actualOrdinaryDiagram.E none

theorem nativeActualOriginalKarExtendingIdempotent_reads
    (D : NativeActualOriginalKarMarkedChoice U) :
    nativeActualOriginalKarExtendingIdempotent D = D.projection ≫ D.unit :=
  D.actualOrdinaryDiagram_reads_free

theorem nativeActualOriginalKarExtendingFixed_reads
    (D : NativeActualOriginalKarMarkedChoice U) :
    ∃ I : nativeStructureModule (independentOldRawScheme K) ≅
      nativeActualModuleFixedSummand (nativeActualOriginalKarExtendingIdempotent D),
      I.hom ≫ nativeActualModuleFixedInclusion
        (nativeActualOriginalKarExtendingIdempotent D) = D.unit := by
  rw [nativeActualOriginalKarExtendingIdempotent_reads D]
  exact ⟨nativeActualMarkedStructure_fixedIso D.unit D.projection D.isSplit,
    nativeActualMarkedStructure_fixedIso_reads_unit D.unit D.projection D.isSplit⟩

#print axioms nativeActualOriginalKarExtendingIdempotent_reads
#print axioms nativeActualOriginalKarExtendingFixed_reads
end HigherReconstruction.D5ActualAffine
end
