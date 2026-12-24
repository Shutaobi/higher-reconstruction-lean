import HigherReconstruction.KSHull
import HigherReconstruction.DiagonalKnorrerEligible
import HigherReconstruction.DiagonalBRTVGivenPerfChosenTwistSelectedProbePrimitive21
import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! The arbitrary-dimensional nonfree MCM reconstruction in Proposition 4.2
uses the intrinsic closed-point cut, not the whole singularity category of
an NCCR. Connect the actual NQ cut to both canonical supported models by
the same original normalized chart on each side. The canonical chart
identification is available from the previously proved given-Perf witness
specialized to the identity of the single original supported category. No
cross-side equivalence of singularity categories is used at that step. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
open Hyperbolic Fibre
variable {k I D R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype D]
  [CommRing R] [Algebra k R] [IsLocalRing R]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2800000 in
/-- For a *single* original equation, the actual chart route from its
normalized matrix factors to its own canonical supported SY model.
The existing printed Hull route is specialized to the identity Perf
equivalence, so no choice of a cross-side point is required. -/
theorem originalNormalizedChartToCanonicalSupported42
    (A : Split k I D) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (H : Hoch.Uniform.{0,0} k) :
    Nonempty (Route A.normalized.chart.geometry
      (actualSYReferenceSingularity31 k (R:=R)).supported) := by
  let L : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation A e) :=
    Fibre.constructedProjectiveQuartetInputsOfStacks090R31 (Source.presentation A e)
      (Source.regular_fibre A nz) (Fintype.card I - 1)
      (Source.normalizedEquationCardPred31 A nz) hNamed
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hCW hStacks
  let S := actualSYReferenceSingularity31 k (R:=R)
  let o := L.orlov31 (Source.regular_fibre A nz)
  let P₀ := intrinsicPerf S.supported
    (Hyperbolic.supported_ready (A.preserves_nonzero nz) A.normalized.chart.h o)
  let ident : OnPerfect S.supported S.supported :=
    ⟨P₀,P₀,Route.identityLeg P₀.model⟩
  obtain ⟨_,_,qR,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    actualCanonicalGivenPerf_chosenTwistSelectedProbePrimitive21 A A e e nz nz L L ident H
  exact ⟨(Chart.originalChartLiteralHullEntryRoute21 A.normalized.chart
    (Source.splitClosed A)).trans qR⟩

#print axioms originalNormalizedChartToCanonicalSupported42
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw

end
