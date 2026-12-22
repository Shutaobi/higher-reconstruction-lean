import D5ActualOriginalKarTracePathCommonScalar

/-! The second composition is tested by the old actual chosen
presentation's 5012 initiality. The original old End, its Cartan
scalar, and every original mark are preserved. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer.Extending.AffinePresentation

universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

theorem actualOldEnd_trace_old :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    D.actualTracePathToOldEndOverCartan.comp D.actualOldEndToTracePath =
      AlgHom.id (OriginalParameters K) (End U) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  let f := D.actualTracePathToOldEndOverCartan
  let g := D.actualOldEndToTracePath
  let L := D.actualOrdinaryDiagram
  change f.comp g = AlgHom.id (OriginalParameters K) (End U)
  obtain ⟨Fv, Fa, Fu, Fz⟩ := D.actualTracePathToOldEnd_marks
  obtain ⟨Gv, Ga, Gu, Gz⟩ := D.actualOldEndToTracePath_marks
  have h : (∀ v, (f.comp g) (L.E v) = L.E v) ∧
      (∀ a, (f.comp g) (L.X a) = L.X a) ∧
      (f.comp g) L.U = L.U ∧ (f.comp g) L.Z = L.Z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      change D.actualTracePathToOldEnd (D.actualOldEndToTracePath (L.E v)) = L.E v
      rw [Gv v, Fv v]
    · intro a
      change D.actualTracePathToOldEnd (D.actualOldEndToTracePath (L.X a)) = L.X a
      rw [Ga a, Fa a]
    · change D.actualTracePathToOldEnd (D.actualOldEndToTracePath L.U) = L.U
      rw [Gu, Fu]
    · change D.actualTracePathToOldEnd (D.actualOldEndToTracePath L.Z) = L.Z
      rw [Gz, Fz]
  obtain ⟨q, _hq, unique⟩ := D.actualOrdinaryDiagram_universal L
  exact (unique (f.comp g) h).trans
    (unique (AlgHom.id (OriginalParameters K) (End U)) ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩).symm

#print axioms actualOldEnd_trace_old
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
