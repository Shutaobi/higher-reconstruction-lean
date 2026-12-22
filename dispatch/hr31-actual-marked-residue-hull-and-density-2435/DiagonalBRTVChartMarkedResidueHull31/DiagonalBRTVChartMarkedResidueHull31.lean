import HigherReconstruction.DiagonalBRTVSingHull
import HigherReconstruction.DiagonalGraphGenerator
import HigherReconstruction.DiagonalBRTVSliceMarkedRestriction31

/-! The supported cut of the original BRTV/PV through-route still carries
the actual Keller chart generator to the actual residue object. This does
not replace that object by any split-generator, nor assume density of
the marked singleton in the entire unsliced singularity category. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved
  DiagonalWeights FormalDiagonalHessian DiagonalEnriched DiagonalDGA
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {p : Periodic A} {φ : k →+* A}
    {K : Probe A p} {D : Category.{u,v,v+1} k} {T : D.Obj}

theorem intrinsic_carries_label31 (r : Route (factors p φ) D) (hk : r.carries K T) :
    ∃ q : Route (framed φ (Cones.Thick φ K)) (D.hull T),
      q.carries ⟨K,.start⟩ ⟨T,.base⟩ :=
  restrict_carries_label31 r (Cones.Thick φ K) (D.dg.Hull T)
    (fun _ _ h => Iff.trans ⟨to_hull,from_hull⟩ (r.hull_iff hk h)) ⟨K,.start⟩ ⟨T,.base⟩ hk

end HigherReconstruction.PointRecovery.Morita.Slice

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open Axis.MatrixBar.FirstJet
universe u v
variable {k : Type u} [Field k] [CharZero k] {I : Type u} {J : Type v} [Fintype I]
    [DecidableEq I] [Fintype J] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
    {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential} {S : Singularity k R}

abbrev supportedResidueLabel31 (S : Singularity k R) : S.supported.Obj :=
  ⟨S.residue,Table.Hull.base⟩

theorem Comparison.restrict_carries_chart_point31 (u : Comparison A e S) (nz : A.potential ≠ 0) :
    ∃ q : Route A.normalized.chart.geometry S.supported,
      q.carries A.normalized.chart.Kpoint (supportedResidueLabel31 S) :=
  Slice.intrinsic_carries_label31 (u.through nz) (u.marks nz)

theorem Comparison.carries_chart_thick_to_actual_residue31 (u : Comparison A e S) (nz : A.potential ≠ 0)
    (X : A.normalized.chart.geometry.Obj) (Y : S.model.Obj)
    (h : (u.through nz).carries X.val Y) :
    S.model.dg.Hull S.residue Y :=
  (u.through nz).into_hull (u.marks nz) h (Slice.to_hull X.property)

#print axioms HigherReconstruction.PointRecovery.Morita.Slice.intrinsic_carries_label31
#print axioms Comparison.restrict_carries_chart_point31
#print axioms Comparison.carries_chart_thick_to_actual_residue31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
