import D5ActualAffineCBHTraceOrdinaryPathMarked

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance traceOrdinaryRead_origin_alg :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)

def traceOrdinaryPathRead : TracePi K →ₐ[ActualCBHAffineTraceBase K] TraceOrdinaryPi K :=
  Classical.choose ((traceMarked_universal K) (traceOrdinaryPathMarked K)).exists

theorem traceOrdinaryPathRead_marks :
    (∀ i, traceOrdinaryPathRead K ((traceMarked K).E i) = (ordinaryZeroPathMarked K).E i) ∧
      (∀ a, traceOrdinaryPathRead K ((traceMarked K).X a) = (ordinaryZeroPathMarked K).X a) ∧
      traceOrdinaryPathRead K (traceMarked K).U = (ordinaryZeroPathMarked K).U ∧
      traceOrdinaryPathRead K (traceMarked K).Z = (ordinaryZeroPathMarked K).Z := by
  have h := Classical.choose_spec ((traceMarked_universal K) (traceOrdinaryPathMarked K)).exists
  have hm := traceOrdinaryPathMarked_marks K
  change (∀ i, traceOrdinaryPathRead K ((traceMarked K).E i) = (traceOrdinaryPathMarked K).E i) ∧
    (∀ a, traceOrdinaryPathRead K ((traceMarked K).X a) = (traceOrdinaryPathMarked K).X a) ∧
    traceOrdinaryPathRead K (traceMarked K).U = (traceOrdinaryPathMarked K).U ∧
    traceOrdinaryPathRead K (traceMarked K).Z = (traceOrdinaryPathMarked K).Z at h
  simpa only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2] using h

theorem traceOrdinaryPathRead_extending :
    traceOrdinaryPathRead K (traceE0 K) = e (fun _ : Option V => (0 : K)) none :=
  ((congrArg (traceOrdinaryPathRead K) (traceMarked_extending K).symm).trans
    ((traceOrdinaryPathRead_marks K).1 none)).trans
    (markedFromCartan_E (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K) none)

#print axioms traceOrdinaryPathRead_marks
#print axioms traceOrdinaryPathRead_extending
end AffinePresentation
