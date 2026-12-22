import D5ActualOriginalKarTracePathCommonScalar

/-! The first composition is tested by the independent trace
initiality on its actual six vertices and every opposed arrow. -/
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

theorem actualTracePath_old_trace :
    letI := actualTraceEndAlgebra (U := U)
    D.actualOldEndToTracePathOverTrace.comp D.actualTracePathToOldEnd =
      AlgHom.id (ActualCBHAffineTraceBase K) (TracePi K) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  let f := D.actualTracePathToOldEnd
  let g := D.actualOldEndToTracePathOverTrace
  let L := traceMarked K
  change g.comp f = AlgHom.id (ActualCBHAffineTraceBase K) (TracePi K)
  obtain ⟨Fv, Fa, Fu, Fz⟩ := D.actualTracePathToOldEnd_marks
  obtain ⟨Gv, Ga, Gu, Gz⟩ := D.actualOldEndToTracePath_marks
  have h : (∀ v, (g.comp f) (L.E v) = L.E v) ∧
      (∀ a, (g.comp f) (L.X a) = L.X a) ∧
      (g.comp f) L.U = L.U ∧ (g.comp f) L.Z = L.Z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      change D.actualOldEndToTracePath (D.actualTracePathToOldEnd ((traceMarked K).E v)) = (traceMarked K).E v
      rw [Fv v, Gv v]
    · intro a
      change D.actualOldEndToTracePath (D.actualTracePathToOldEnd ((traceMarked K).X a)) = (traceMarked K).X a
      rw [Fa a, Ga a]
    · change D.actualOldEndToTracePath (D.actualTracePathToOldEnd (traceMarked K).U) = (traceMarked K).U
      rw [Fu, Gu]
    · change D.actualOldEndToTracePath (D.actualTracePathToOldEnd (traceMarked K).Z) = (traceMarked K).Z
      rw [Fz, Gz]
  obtain ⟨q, _hq, unique⟩ := traceMarked_universal K L
  exact (unique (g.comp f) h).trans
    (unique (AlgHom.id (ActualCBHAffineTraceBase K) (TracePi K)) ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩).symm

#print axioms actualTracePath_old_trace
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
