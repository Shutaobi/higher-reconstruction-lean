import D5ActualAffineCBHTraceOrdinaryPathMarked
import D5ActualAffineCBHTraceOrdinaryCoordinateRead

/-! The ordinary zero-moment evaluation uses the same canonical
matrix slots, and the actual initial marked zero path diagram. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u
variable (K : Type u) [Field K] [CharZero K]

def ordinaryZeroRepMarked :
    Extended (fun _ : Fin 5 => (0 : K)) (Mat (TraceOrdinaryCoordinate K)) :=
  coordinateMarked (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K)

omit [CharZero K] in
private theorem ordinaryZeroPathUniversal : Universal (ordinaryZeroPathMarked K) :=
  markedFromCartan_universal (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K)

def ordinaryZeroPiEvaluation : TraceOrdinaryPi K →ₐ[K] Mat (TraceOrdinaryCoordinate K) :=
  Classical.choose ((ordinaryZeroPathUniversal K) (ordinaryZeroRepMarked K)).exists

omit [CharZero K] in
theorem ordinaryZeroPiEvaluation_marks :
    (∀ i, ordinaryZeroPiEvaluation K ((ordinaryZeroPathMarked K).E i) = E (TraceOrdinaryCoordinate K) i) ∧
    (∀ a, ordinaryZeroPiEvaluation K ((ordinaryZeroPathMarked K).X a) =
      coordinateArrow (fun _ : Option V => (0 : K)) (.finite a)) ∧
    ordinaryZeroPiEvaluation K (ordinaryZeroPathMarked K).U =
      coordinateArrow (fun _ : Option V => (0 : K)) .out ∧
    ordinaryZeroPiEvaluation K (ordinaryZeroPathMarked K).Z =
      coordinateArrow (fun _ : Option V => (0 : K)) .back := by
  have h := Classical.choose_spec ((ordinaryZeroPathUniversal K) (ordinaryZeroRepMarked K)).exists
  exact ⟨fun i => (h.1 i).trans
    (coordinateMarked_E (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K) i), h.2⟩

#print axioms ordinaryZeroPiEvaluation_marks
end UniversalDelta
