import D5ActualAffineCBHExtendedMapPushScalars
import D5ActualAffineCBHTraceOrdinaryPathRead

/-! A trace-based homomorphism into an algebra at the true ordinary
origin gives precisely a zero-marked diagram on that same algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {A : Type u} [Ring A] [Algebra K A]

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
abbrev TraceOrdinaryTargetHom : Type u :=
  letI : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
  TracePi K →ₐ[ActualCBHAffineTraceBase K] A

variable (g : TraceOrdinaryTargetHom K (A := A))

private theorem actualOriginTargetParams :
    (fun j : Fin 5 => algebraMap (ActualCBHAffineTraceBase K) K (originalCBHTraceCartanRead K j)) =
      (fun _ => 0) :=
  funext (traceOrdinaryOrigin_Cartan K)

def traceOrdinaryTargetMarked : Extended (fun _ : Fin 5 => (0 : K)) A := by
  letI : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
  letI : IsScalarTower (ActualCBHAffineTraceBase K) K A := traceOriginTower K A
  exact extendedChangeParameter (actualOriginTargetParams K)
    (extendedPushScalars (S := K) (extendedMapAlgebra (traceMarked K) g))

theorem traceOrdinaryTargetMarked_marks :
    (traceOrdinaryTargetMarked K g).E = (fun i => g ((traceMarked K).E i)) ∧
      (traceOrdinaryTargetMarked K g).X = (fun a => g ((traceMarked K).X a)) ∧
      (traceOrdinaryTargetMarked K g).U = g (traceMarked K).U ∧
      (traceOrdinaryTargetMarked K g).Z = g (traceMarked K).Z := by
  letI : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
  letI : IsScalarTower (ActualCBHAffineTraceBase K) K A := traceOriginTower K A
  exact extendedChangeParameter_marks (actualOriginTargetParams K)
    (extendedPushScalars (S := K) (extendedMapAlgebra (traceMarked K) g))

omit [CharZero K] in
theorem actualOrdinaryPathMarked_universal : Universal (ordinaryZeroPathMarked K) :=
  markedFromCartan_universal (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K)

def traceOrdinaryPathLift : TraceOrdinaryPi K →ₐ[K] A :=
  Classical.choose ((actualOrdinaryPathMarked_universal K) (traceOrdinaryTargetMarked K g)).exists

theorem traceOrdinaryPathLift_marks :
    (∀ i, traceOrdinaryPathLift K g ((ordinaryZeroPathMarked K).E i) = g ((traceMarked K).E i)) ∧
      (∀ a, traceOrdinaryPathLift K g ((ordinaryZeroPathMarked K).X a) = g ((traceMarked K).X a)) ∧
      traceOrdinaryPathLift K g (ordinaryZeroPathMarked K).U = g (traceMarked K).U ∧
      traceOrdinaryPathLift K g (ordinaryZeroPathMarked K).Z = g (traceMarked K).Z := by
  have h := Classical.choose_spec ((actualOrdinaryPathMarked_universal K) (traceOrdinaryTargetMarked K g)).exists
  have hr := traceOrdinaryTargetMarked_marks K g
  simpa only [traceOrdinaryPathLift, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2] using h

#print axioms traceOrdinaryTargetMarked_marks
#print axioms traceOrdinaryPathLift_marks
end AffinePresentation
