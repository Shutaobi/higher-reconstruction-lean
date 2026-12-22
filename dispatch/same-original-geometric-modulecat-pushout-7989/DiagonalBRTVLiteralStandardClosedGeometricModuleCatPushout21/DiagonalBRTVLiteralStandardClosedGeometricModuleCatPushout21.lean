import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21
import HigherReconstruction.DiagonalModuleCatPushoutOfLinearUMP21

/-! The four actual maps of the original closed-arrow square form a
categorical pushout in the original R-module category. The vertex is
the actual Coker of the original standard block cone. This is not a
claim that a stable triangle or a connecting-class comparison follows
without the original Frobenius and suspension data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedGeometricRTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedGeometricRTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_isModuleCatPushout21 (a : (ℒ).ZMap Q T 0) :
    IsPushout
      (ModuleCat.ofHom (s.onLiteralClosedCoker31 a))
      (ModuleCat.ofHom (literalShiftInclR31 s Q.down))
      (ModuleCat.ofHom (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i))
      (ModuleCat.ofHom (literalStandardClosedCokerBottomR21 s a)) := by
  refine moduleCatIsPushoutOfPointwiseLinearUMP21
    (s.onLiteralClosedCoker31 a)
    (literalShiftInclR31 s Q.down)
    (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)
    (literalStandardClosedCokerBottomR21 s a) ?_ ?_
  · intro x
    exact (literalStandardClosedCoker_pushSquareR21 s a x).symm
  · intro D l r h
    exact literalStandardClosedCoker_isPushoutR21 (M := (D : Type u)) s a l r h

#print axioms literalStandardClosedCoker_isModuleCatPushout21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
