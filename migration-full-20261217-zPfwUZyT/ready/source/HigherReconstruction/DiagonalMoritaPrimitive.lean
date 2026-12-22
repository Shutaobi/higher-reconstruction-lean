import HigherReconstruction.DiagonalMoritaConclude
import HigherReconstruction.HHBarCharHyperSpan
import HigherReconstruction.DiagonalPointShape
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open Characteristic.K Characteristic.K.Axis Characteristic.K.Axis.Hyper
open Characteristic.K.Axis.MatrixBar
open DiagonalPowerBoxes DiagonalMixed CompletedDiagonalOperators
open CompletedDiagonalSpecialization KoszulExteriorCone MvPowerSeries
variable [CharZero k] {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
    {T : Finset I} {b : I → P k I} {y w : J → I} {s : Option I}
    {F : P k I} (B : Blocks T b y w) (hb : Splits F b)
set_option maxRecDepth 4200

/-- The actual k-linear dg algebra of the chosen ordinary primitive. -/
abbrev primitiveEnd := Endk (algebraMap k (R k I)) (B.primitive hb)

theorem corner_link (ad : Adapted T b) :
    Zigzag (primitiveEnd B hb) (B.ordinaryP ad (fun _ => true)).algebra :=
  Zigzag.right _ (B.primitiveIso hb ad).quasi

theorem twist_link (M : Omission T b) (t : k) :
    Zigzag (primitiveEnd B hb)
      (Endk (algebraMap k (R k I)) (B.primitiveTwist hb M t)) := by
  have q := B.primitive_span hb M t
  exact (Zigzag.right (B.fromReduced hb M.ad) q.1).symm.trans
    (Zigzag.right (B.fromReducedTwist hb M t) q.2)

theorem primitive_local (ad : Adapted T b) (N : Corner.Normal s y w b)
    (h : ∀ i, constantCoeff (b i) = 0) :
    IsLocalRing (H0 (primitiveEnd B hb)) := by
  haveI : IsLocalRing (H0 (B.ordinaryP ad (fun _ => true)).algebra) :=
    Corner.ordinary_local B ad (Corner.ordinary_shape B N h)
  obtain ⟨e⟩ := (corner_link B hb ad).symm.viaH0
  exact Corner.via_local e

#print axioms corner_link
#print axioms twist_link
#print axioms primitive_local
end HigherReconstruction.PointRecovery.Morita
end
