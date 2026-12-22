import HigherReconstruction.DiagonalBRTVSliceAllMatchedRestriction21
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31
import HigherReconstruction.DiagonalBRTVReversible

/-! One route carries both the original chart point and its actual
parameter −1 twist into the already fixed canonical residue Hull.
Neither the two source labels nor the two images are identified. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved
  DiagonalWeights FormalDiagonalHessian DiagonalEnriched DiagonalDGA
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {p : Periodic A} {φ : k →+* A}
    {K : Probe A p} {D : Category.{u,v,v+1} k} {T : D.Obj}

theorem intrinsic_restrict_carries_allPairs21 (r : Route (factors p φ) D) (hk : r.carries K T) :
    ∃ q : Route (framed φ (Cones.Thick φ K)) (D.hull T),
      ∀ (x : Subtype (Cones.Thick φ K)) (y : Subtype (D.dg.Hull T)),
        r.carries x.val y.val → q.carries x y :=
  restrict_carries_allPairs21 r (Cones.Thick φ K) (D.dg.Hull T)
    (fun _ _ h => Iff.trans ⟨to_hull,from_hull⟩ (r.hull_iff hk h))

#print axioms intrinsic_restrict_carries_allPairs21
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

abbrev originalChartTwistLabel21 (W : Potential k A.normalized.T) :
    A.normalized.chart.geometry.Obj :=
  ⟨A.normalized.chart.twist W,A.normalized.chart.twist_in_thick W⟩

theorem Comparison.restrict_carries_chart_point_and_twist21 (u : Comparison A e S)
    (nz : A.potential ≠ 0) (W : Potential k A.normalized.T) :
    ∃ (q : Route A.normalized.chart.geometry S.supported) (V : S.supported.Obj),
      q.carries A.normalized.chart.Kpoint (supportedResidueLabel31 S) ∧
      q.carries (originalChartTwistLabel21 (A:=A) W) V ∧
      (u.through nz).carries (originalChartTwistLabel21 (A:=A) W).val V.val := by
  let X := originalChartTwistLabel21 (A:=A) W
  obtain ⟨q,hq⟩ := Slice.intrinsic_restrict_carries_allPairs21 (u.through nz) (u.marks nz)
  obtain ⟨Y,hY⟩ := (u.through nz).total.1 X.val
  let V : S.supported.Obj := ⟨Y,u.carries_chart_thick_to_actual_residue31 nz X Y hY⟩
  exact ⟨q,V,hq A.normalized.chart.Kpoint (supportedResidueLabel31 S) (u.marks nz),
    hq X V hY,hY⟩

#print axioms originalChartTwistLabel21
#print axioms Comparison.restrict_carries_chart_point_and_twist21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
