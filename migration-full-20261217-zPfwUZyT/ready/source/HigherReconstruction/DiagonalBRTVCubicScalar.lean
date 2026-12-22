import HigherReconstruction.DiagonalBRTVTwist
import HigherReconstruction.DiagonalNilScalar
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace CubicTest
variable {i j l : T}
set_option maxRecDepth 4500


variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    (P₀ : Probe (R k I) (curvature F) → Prop) (s : I)
local notation "φ" => (algebraMap k (R k I))

omit [CharZero k] in
theorem zero_at_point (h : P₀ (PointRecovery.point hb)) :
    (Morita.scalar φ P₀ (X s)).val ⟨PointRecovery.point hb,h⟩ = 0 :=
  (Morita.kills_iff _ _ _ _).mpr ⟨PointRecovery.kill hb s⟩

theorem at_changed (h : P₀ (Differential.changed hb M t).object)
    (x : cycles (twisted M t).c 0) (e : x.val.val = CompletedDiagonalOperators.scalar (coord k s)) :
    (Morita.scalar φ P₀ (X s)).val ⟨(Differential.changed hb M t).object,h⟩ =
      onH (Differential.twistIso hb M t).arrow.f 0 (cls (twisted M t).c 0 x) := by
  rw [onH_cls]
  apply congrArg (cls (Endk φ (Differential.changed hb M t).object).c 0)
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change (X s : R k I) • (show Space k I from z) = x.val.val z
  rw [e,scalar_apply]
  exact (IsScalarTower.algebraMap_smul (Target k I) (X s : R k I)
    (show Space k I from z)).symm

theorem nonzero_at_changed (h : P₀ (Differential.changed hb M t).object)
    (x : cycles (twisted M t).c 0) (e : x.val.val = CompletedDiagonalOperators.scalar (coord k s))
    (w : cls (twisted M t).c 0 x ≠ 0) :
    (Morita.scalar φ P₀ (X s)).val ⟨(Differential.changed hb M t).object,h⟩ ≠ 0 := by
  rw [at_changed hb M t P₀ s h x e]
  intro z
  apply w
  apply (onH_bij _ (Differential.twistIso hb M t).quasi 0).1
  rw [map_zero]
  exact z

#print axioms zero_at_point
#print axioms at_changed
#print axioms nonzero_at_changed

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
