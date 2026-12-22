import HigherReconstruction.DiagonalBRTVLiteralStableHeadCanonicalAdjustedRows21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfBivariantDiagram21

/-! Apply the exact fixed-row qPerf comparison to the canonical literal Z,
using the supplied g (not silently replacing it by Coker(a)). The middle
J_Q is its own verified native one. The other, prescribed row on W is
untouched. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStableHeadQPerfTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStableHeadQPerfTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStableHeadCanonicalQPerfDiagram21 (a : (ℒ).ZMap Q T 0) (aAff : Affine F)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :=
  let J := s.literalShiftFreeCoh31 Q.down
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let S₀ := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let top := literalSignedShiftSlice21 s Q aAff
  let bot := literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor
  let b := literalStableHeadCanonicalFreeLeg21 s a d
  let h := literalStableHeadCanonicalAdjustedRows21 s a aAff.nonzerodivisor g d hd
  letI : Module.Projective R J.M := literalShiftFreeCoh_projective21 s Q.down
  literalFixedStableRowsQPerfDiagram21 s J Z S₀ top bot g b h.1 h.2

#print axioms literalStableHeadCanonicalQPerfDiagram21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
