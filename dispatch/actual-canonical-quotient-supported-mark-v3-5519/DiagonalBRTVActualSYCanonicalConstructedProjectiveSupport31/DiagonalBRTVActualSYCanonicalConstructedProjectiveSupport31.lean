import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVActualSYCanonicalOrlovEntrySupport31

/-! Canonical closed-point support of the actual normalized chart.
Specialize the physically constructed-projective Orlov/Entry with one
precisely typed fibre packet. No original Z, Presentation, or rho
enters this marked canonical support statement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

def actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 (nz : A.potential ≠ 0)
    (p : ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
      (F:=A.normalized.potential) (Source.presentation A e)) :
    Singularity.Comparison A e (Srefc) :=
  actualSYCanonicalComparisonOfOrlovEntry31 A e
    (p.orlov31 (Source.regular_fibre A nz)) (p.entry31 (Source.regular_fibre A nz))

theorem actualSYCanonicalConstructedProjectiveSupported_mark31 (nz : A.potential ≠ 0)
    (p : ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
      (F:=A.normalized.potential) (Source.presentation A e)) :
    ∃ r : Route A.normalized.chart.geometry (Srefc).supported,
      r.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (Srefc)) :=
  (actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).restrict_carries_chart_point31 nz

#print axioms actualSYCanonicalComparisonOfConstructedProjectiveQuartet31
#print axioms actualSYCanonicalConstructedProjectiveSupported_mark31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
