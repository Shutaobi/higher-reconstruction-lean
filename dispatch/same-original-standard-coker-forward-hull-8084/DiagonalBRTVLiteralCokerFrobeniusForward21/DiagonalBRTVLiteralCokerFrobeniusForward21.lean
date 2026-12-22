import HigherReconstruction.DiagonalBRTVLiteralCokerFrobeniusForwardSplit21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerExactRow21
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrder21

/-! The same original Coker sends the original standard cone
closure into geometric forward closure on actual finite R-modules.
Only literal signed-shift and closed-cone short exact rows are used.
In particular, no whole triangle, geometric Thick identification,
nonfree-locus order, or hOrder is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (aAff : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d)
variable {Pred : Coh R → Prop}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include aAff hBase in
theorem literalCokerFrobeniusConeClosed21
    (hp : ActualCohFrobeniusForwardClosed21 d Pred)
    {Q T : Z2.Label F} (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (hQ : Pred (s.entryCok Q.down)) (hT : Pred (s.entryCok T.down)) :
    Pred (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down) := by
  let Z := literalStandardConeOfClosed21 φ₀ a
  let W := Factor.literalSuspendFactor31 Q.down
  exact hp.extension (A:=s.entryCok T.down) (E:=s.entryCok Z.down) (B:=s.entryCok W)
    (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)
    (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
    (s.literalEntryCokDepth31 aAff T.down d hBase)
    (s.literalEntryCokDepth31 aAff Z.down d hBase)
    (s.literalEntryCokDepth31 aAff W d hBase)
    (literalStandardClosedCoker_shortExactR21 s a aAff.nonzerodivisor) hT
    (literalCokerFrobeniusShiftClosed21 s aAff d hBase hp Q.down hQ)

include aAff hBase in
theorem literalStandardConeClosure_toActualCohFrobeniusForward21
    {U V : Z2.Label F} (h : literalStandardConeClosure21 k U V) :
    actualCohFrobeniusForwardHull21 d (s.entryCok U.down) (s.entryCok V.down) := by
  intro C hp hU
  refine h (fun X => C (s.entryCok X.down)) ?_ ?_ hU
  · intro Q T n e hT
    exact literalCokerFrobeniusGrSplitClosed21 s aAff d hBase hp e hT
  · intro Q T a hQ hT
    exact literalCokerFrobeniusConeClosed21 s aAff d hBase hp a hQ hT

#print axioms literalCokerFrobeniusConeClosed21
#print axioms literalStandardConeClosure_toActualCohFrobeniusForward21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
