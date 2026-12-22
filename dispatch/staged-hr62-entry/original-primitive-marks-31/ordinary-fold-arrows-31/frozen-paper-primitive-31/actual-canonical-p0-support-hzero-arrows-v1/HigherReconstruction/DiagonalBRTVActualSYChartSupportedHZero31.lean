import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZero31
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31

/-! Apply the strict ordinary restriction to the paper's actual
normalized chart support and actual canonical residue hull. The
compatible predicate is proved by the same marked route's hull_iff. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
open SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}

namespace Singularity.Comparison
variable {S : Singularity k R} (U : Singularity.Comparison A e S)
variable (nz : A.potential ≠ 0)
local notation "φ" => algebraMap k (P k I)
local notation "K₀" => point A.normalized.chart.hb

def originalChartHZeroInclusion31 (A : Split k I J) :
    Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg ⥤
      Table.OriginalHZeroObj31 (free A.normalized.potential).dg :=
  Slice.originalHZeroCutInclusion31 (free A.normalized.potential)
    (Cones.Thick (algebraMap k (P k I)) (point A.normalized.chart.hb))

def originalResidueHZeroInclusion31 (S : Singularity k R) :
    Table.OriginalHZeroObj31 S.supported.dg ⥤ Table.OriginalHZeroObj31 S.model.dg :=
  Slice.originalHZeroCutInclusion31 S.model (S.model.dg.Hull S.residue)

def originalSupportHZeroFunctor31 :
    Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg ⥤
      Table.OriginalHZeroObj31 S.supported.dg :=
  (U.through nz).originalHZeroCutFunctor31 (Cones.Thick φ K₀)
    (S.model.dg.Hull S.residue) (fun _ _ h =>
      Iff.trans ⟨Slice.to_hull,Slice.from_hull⟩ ((U.through nz).hull_iff (U.marks nz) h))

theorem originalSupportHZeroFunctor_fac31 :
    U.originalSupportHZeroFunctor31 nz ⋙ originalResidueHZeroInclusion31 S =
      originalChartHZeroInclusion31 A ⋙ (U.through nz).originalHZeroEquiv31.functor :=
  rfl

#print axioms originalSupportHZeroFunctor31
#print axioms originalSupportHZeroFunctor_fac31
end Singularity.Comparison

namespace Source.Raw
attribute [local irreducible] Source.presentation
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

def canonicalPrintedSupportHZeroFunctor31 (A : Split k I J)
    (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
    (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
      (F:=A.normalized.potential) (Source.presentation A e)) :
    Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg ⥤
      Table.OriginalHZeroObj31 (Srefc).supported.dg :=
  (actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).originalSupportHZeroFunctor31 nz

#print axioms canonicalPrintedSupportHZeroFunctor31
end Source.Raw
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
