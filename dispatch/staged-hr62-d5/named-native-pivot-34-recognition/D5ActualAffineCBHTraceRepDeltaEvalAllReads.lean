import D5ActualAffineCBHTraceRepDeltaEval

/-! Exact named generator reads of the actual universal δ-matrix
evaluation. Extensionality is on the same original Cartan marking
transported to the literal trace-parameter path quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
variable (K : Type u) [Field K] [CharZero K]

theorem traceRepPiEvaluation_arrow (a : Edge) :
    traceRepPiEvaluation K ((traceMarked K).X a) = coordinateArrow (traceParam K) (.finite a) :=
  (Classical.choose_spec ((traceMarked_universal K) (traceRepMarked K)).exists).2.1 a

theorem traceRepPiEvaluation_out :
    traceRepPiEvaluation K (traceMarked K).U = coordinateArrow (traceParam K) .out :=
  (Classical.choose_spec ((traceMarked_universal K) (traceRepMarked K)).exists).2.2.1

theorem traceRepPiEvaluation_back :
    traceRepPiEvaluation K (traceMarked K).Z = coordinateArrow (traceParam K) .back :=
  (Classical.choose_spec ((traceMarked_universal K) (traceRepMarked K)).exists).2.2.2

private theorem markArrowAndEnds {R : Type u} [CommRing R] {lam : Option V → R}
    (b : Weyl.Vec R) (h : lam = actualD5AffineMoment b) :
    (∀ a : Edge, (markedFromCartan b h).X a = X lam a) ∧
      (markedFromCartan b h).U = U lam ∧ (markedFromCartan b h).Z = Z lam := by
  subst lam
  exact ⟨fun _ => rfl, rfl, rfl⟩

theorem traceMarked_ext_on_actual_marks {S : Type v} [Ring S] [Algebra (ActualCBHAffineTraceBase K) S]
    {f g : TracePi K →ₐ[ActualCBHAffineTraceBase K] S}
    (he : ∀ i : Option V, f ((traceMarked K).E i) = g ((traceMarked K).E i))
    (hx : ∀ a : Edge, f ((traceMarked K).X a) = g ((traceMarked K).X a))
    (hu : f (traceMarked K).U = g (traceMarked K).U)
    (hz : f (traceMarked K).Z = g (traceMarked K).Z) : f = g := by
  have h := markArrowAndEnds (originalCBHTraceCartanRead K) (traceParam_eq_originalCartan K)
  apply algebraHom_ext_on_marked_generators (traceParam K)
  · simpa only [traceMarked, markedFromCartan_E] using he
  · simpa only [traceMarked, h.1] using hx
  · simpa only [traceMarked, h.2.1] using hu
  · simpa only [traceMarked, h.2.2] using hz

#print axioms traceRepPiEvaluation_arrow
#print axioms traceRepPiEvaluation_out
#print axioms traceRepPiEvaluation_back
#print axioms traceMarked_ext_on_actual_marks
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
