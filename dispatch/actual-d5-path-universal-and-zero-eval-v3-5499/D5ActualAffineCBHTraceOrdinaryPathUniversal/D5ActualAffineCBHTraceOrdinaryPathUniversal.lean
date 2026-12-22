import D5ActualAffineCBHTraceOrdinaryPathTarget
import D5ActualAffineCBHTraceRepDeltaEvalAllReads

/-! Literal noncommutative base-change universal property at the
ordinary trace origin. The same signed path read is the map in the
factorization; no independently isomorphic ordinary algebra is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open UniversalDelta (traceMarked_ext_on_actual_marks)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {A : Type u} [Ring A] [Algebra K A]

local instance (priority := 2000) ordinaryPathUProp_sourceAlgebra :
    Algebra (ActualCBHAffineTraceBase K) (TracePi K) :=
  inferInstance

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)
local instance (priority := 2000) ordinaryPathUProp_pi_ground : SMul K (TraceOrdinaryPi K) :=
  (inferInstance : Algebra K (TraceOrdinaryPi K)).toSMul
local instance (priority := 2000) ordinaryPathUProp_pi_origin : SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  (inferInstance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K)).toSMul

local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryPi K) :=
  traceOriginTower K (TraceOrdinaryPi K)
local instance : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K A := traceOriginTower K A

variable (g : TracePi K →ₐ[ActualCBHAffineTraceBase K] A)

theorem traceOrdinaryPathLift_comp :
    ((traceOrdinaryPathLift K g).restrictScalars (ActualCBHAffineTraceBase K)).comp
      (traceOrdinaryPathRead K) = g := by
  let f := traceOrdinaryPathLift K g
  have h₁ := traceOrdinaryPathRead_marks K
  have h₂ := traceOrdinaryPathLift_marks K g
  apply traceMarked_ext_on_actual_marks K
  · exact fun i => (congrArg f (h₁.1 i)).trans (h₂.1 i)
  · exact fun a => (congrArg f (h₁.2.1 a)).trans (h₂.2.1 a)
  · exact (congrArg f h₁.2.2.1).trans h₂.2.2.1
  · exact (congrArg f h₁.2.2.2).trans h₂.2.2.2

theorem traceOrdinaryPathUniversal :
    ∃! f : TraceOrdinaryPi K →ₐ[K] A,
      (f.restrictScalars (ActualCBHAffineTraceBase K)).comp (traceOrdinaryPathRead K) = g := by
  refine ⟨traceOrdinaryPathLift K g, traceOrdinaryPathLift_comp K g, ?_⟩
  intro f hf
  have h₁ := traceOrdinaryPathRead_marks K
  have h₂ := traceOrdinaryTargetMarked_marks K g
  have hw := (actualOrdinaryPathMarked_universal K) (traceOrdinaryTargetMarked K g)
  apply hw.unique
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact ((congrArg f (h₁.1 i).symm).trans (AlgHom.congr_fun hf _)).trans (congrFun h₂.1 i).symm
    · intro a
      exact ((congrArg f (h₁.2.1 a).symm).trans (AlgHom.congr_fun hf _)).trans (congrFun h₂.2.1 a).symm
    · exact ((congrArg f h₁.2.2.1.symm).trans (AlgHom.congr_fun hf _)).trans h₂.2.2.1.symm
    · exact ((congrArg f h₁.2.2.2.symm).trans (AlgHom.congr_fun hf _)).trans h₂.2.2.2.symm
  · exact Classical.choose_spec hw.exists

#print axioms traceOrdinaryPathLift_comp
#print axioms traceOrdinaryPathUniversal
end AffinePresentation
