import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetOrlov31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31

/-! Canonical closed-point support, with no arbitrary ambient Z or
Presentation input. Use the same constructed projective pair's Orlov
comparison, actual entry and actual PV arrow on this normalized chart.
The separately fixed original enhancement is not identified by this. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
local notation "fp" => Source.presentation A e
local notation "fa" => Source.regular_fibre A nz
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

variable (Q : NativeAllKoszulPerfectFree31 (fp))
variable (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
variable (hK : NativeAllKoszulPublishedVerdier31 (fp) Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k (fp))

def actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 :
    Singularity.Comparison A e (Srefc) :=
  ⟨actualConstructedProjectiveOrlov31
      (fp) Q (fa) hNamed hLift hK hCW d hcard hObj hOn,
    actualConstructedProjectiveOrlov_entry31
      (fp) Q (fa) hNamed hLift hK hCW d hcard hObj hOn,
    actualSYReferenceKoszul31 k (fp)⟩

include e nz Q hNamed hLift hK hCW d hcard hObj hOn in
theorem actualSYCanonicalConstructedProjectiveSupported_mark31 :
    ∃ r : Route A.normalized.chart.geometry (Srefc).supported,
      r.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (Srefc)) :=
  (actualSYCanonicalComparisonOfConstructedProjectiveQuartet31
    A e nz Q hNamed hLift hK hCW d hcard hObj hOn).restrict_carries_chart_point31 nz

#print axioms actualSYCanonicalComparisonOfConstructedProjectiveQuartet31
#print axioms actualSYCanonicalConstructedProjectiveSupported_mark31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
