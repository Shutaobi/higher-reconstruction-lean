import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31

/-! The actual normalized chart, the actual reference SY, and the actual
closed-point label are all fixed. The comparison only needs the precise
Orlov and Entry data on that same normalization plus the checked SY PV. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation

local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
local notation "fp" => Source.presentation A e

def actualSYCanonicalComparisonOfOrlovEntry31
    (o : Orlov (fp) (Srefc) (ordinary A.normalized.potential))
    (hEntry : o.Entry) : Singularity.Comparison A e (Srefc) :=
  ⟨o,hEntry,actualSYReferenceKoszul31 k (fp)⟩

theorem actualSYCanonicalSupported_mark_ofOrlovEntry31 (nz : A.potential ≠ 0)
    (o : Orlov (fp) (Srefc) (ordinary A.normalized.potential)) (hEntry : o.Entry) :
    ∃ r : _root_.HigherReconstruction.PointRecovery.Morita.Route A.normalized.chart.geometry (Srefc).supported,
      r.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (Srefc)) :=
  (actualSYCanonicalComparisonOfOrlovEntry31 A e o hEntry).restrict_carries_chart_point31 nz

#print axioms actualSYCanonicalComparisonOfOrlovEntry31
#print axioms actualSYCanonicalSupported_mark_ofOrlovEntry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
