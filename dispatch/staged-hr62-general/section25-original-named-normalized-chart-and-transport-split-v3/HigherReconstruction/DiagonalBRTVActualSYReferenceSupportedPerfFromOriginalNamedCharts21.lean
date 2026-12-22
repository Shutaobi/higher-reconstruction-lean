import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31
import HigherReconstruction.DiagonalBRTVOnPerfectSameRoutesTransport31
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31
import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31
import HigherReconstruction.DiagonalBRTVOriginalBRTVonNormalizedComparison21

/-! The original BRTVon and the native named inputs give comparisons through
the very same normalized chart of each original equation. Conjugate the
given unmarked Perf route by the two resulting marked support connectors.
The direction of the original input in original_conditions is reversed
using its very own perfect models and inverse route. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
universe u v

section SameChart
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]

theorem sameChartComparisons_supportedResidueConnector21
    {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} {Z Z₀ : Singularity k R}
    (U : Singularity.Comparison A e Z) (V : Singularity.Comparison A e Z₀)
    (nz : A.potential ≠ 0) :
    ∃ q : Route Z.supported Z₀.supported,
      q.carries (Singularity.supportedResidueLabel31 Z)
        (Singularity.supportedResidueLabel31 Z₀) := by
  obtain ⟨l,hl⟩ := U.restrict_carries_chart_point31 nz
  obtain ⟨r,hr⟩ := V.restrict_carries_chart_point31 nz
  exact ⟨l.symm.trans r,⟨A.normalized.chart.Kpoint,hl,hr⟩⟩

end SameChart

variable {k I J R R' : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {D D' : Type} [Fintype D] [Fintype D']
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

theorem actualSYReference_supportedPerfFromOriginalNamedCharts21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    {Z : Singularity k R} {Z' : Singularity k R'}
    (src : Split.BRTVon Z) (src' : Split.BRTVon Z')
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (p : OnPerfect Z'.supported Z.supported) :
    let S := actualSYReferenceSingularity31 k (R:=R)
    let T := actualSYReferenceSingularity31 k (R:=R')
    ∃ (l : Route Z.supported S.supported) (r : Route Z'.supported T.supported),
      l.carries (Singularity.supportedResidueLabel31 Z) (Singularity.supportedResidueLabel31 S) ∧
      r.carries (Singularity.supportedResidueLabel31 Z') (Singularity.supportedResidueLabel31 T) ∧
      Nonempty (OnPerfect S.supported T.supported) := by
  intro S T
  obtain ⟨U⟩ := originalBRTVon_normalizedComparison21 (A:=A) (e:=e) src nz
  obtain ⟨U'⟩ := originalBRTVon_normalizedComparison21 (A:=B) (e:=e') src' nz'
  let a : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation A e) :=
    Fibre.constructedProjectiveQuartetInputsOfStacks090R31 (Source.presentation A e)
      (Source.regular_fibre A nz) (Fintype.card I - 1) (Source.normalizedEquationCardPred31 A nz)
      hNamed (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hCW hStacks
  let b : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation B e') :=
    Fibre.constructedProjectiveQuartetInputsOfStacks090R31 (Source.presentation B e')
      (Source.regular_fibre B nz') (Fintype.card J - 1) (Source.normalizedEquationCardPred31 B nz')
      hNamed (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R') hCW' hStacks'
  let V : Singularity.Comparison A e S :=
    actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz a
  let V' : Singularity.Comparison B e' T :=
    actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' b
  obtain ⟨l,hl⟩ := sameChartComparisons_supportedResidueConnector21 U V nz
  obtain ⟨r,hr⟩ := sameChartComparisons_supportedResidueConnector21 U' V' nz'
  let p₀ : OnPerfect Z.supported Z'.supported := ⟨p.right,p.left,p.equiv.symm⟩
  exact ⟨l,r,hl,hr,⟨p₀.transportAlongSameRoutes31 l r (V.eligible nz) (V'.eligible nz')⟩⟩

#print axioms sameChartComparisons_supportedResidueConnector21
#print axioms actualSYReference_supportedPerfFromOriginalNamedCharts21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
