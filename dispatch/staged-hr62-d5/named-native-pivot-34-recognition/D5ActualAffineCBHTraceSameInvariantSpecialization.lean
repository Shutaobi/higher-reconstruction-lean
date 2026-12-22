import D5ActualAffineCBHTraceOrdinaryCornerSurj
import D5ActualAffineCBHTraceOrdinaryCornerEntrySquare
import D5ActualAffineCBHTraceOrdinaryInvariantRead

/-! The same relative invariant character specializes to the literal
ordinary extending-corner character, on the invariant rings themselves. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem ordinaryZeroCornerEntry_invariant (a : TraceOrdinaryExtendingCorner K) :
    ordinaryZeroCornerEntry K a ∈ gaugeInvariantSubalgebra (fun _ : Option V => (0 : K)) := by
  obtain ⟨x, rfl⟩ := traceOrdinaryCornerRead_surjective K a
  rw [← traceOrdinaryCornerEntry_square K x]
  exact traceOrdinaryInvariant_mem K (traceRepCornerInvariant K x)

def ordinaryZeroCornerInvariant :
    TraceOrdinaryExtendingCorner K →ₐ[K] gaugeInvariantSubalgebra (fun _ : Option V => (0 : K)) :=
  (ordinaryZeroCornerEntry K).codRestrict (gaugeInvariantSubalgebra (fun _ : Option V => (0 : K)))
    (ordinaryZeroCornerEntry_invariant K)

theorem traceSameInvariantSpecialization_square (x : TraceExtendingCorner K) :
    traceOrdinaryInvariantRead K (traceRepCornerInvariant K x) =
      ordinaryZeroCornerInvariant K (traceOrdinaryCornerRead K x) :=
  Subtype.ext (traceOrdinaryCornerEntry_square K x)

#print axioms ordinaryZeroCornerEntry_invariant
#print axioms traceSameInvariantSpecialization_square
end UniversalDelta
