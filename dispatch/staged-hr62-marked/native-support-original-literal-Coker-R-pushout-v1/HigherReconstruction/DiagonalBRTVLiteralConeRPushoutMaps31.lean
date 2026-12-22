import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutMaps31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31

/-! All three arrows in the actual Coker pushout descend through
the same original Fibre action, not through an arbitrary copy
of the hypersurface or a different representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => Factor.literalConeFactor31 Q T g h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeCokerSourceR31 : (s.entryCok Q).M →ₗ[R] (s.entryCok T).M :=
  s.descendMap Q.killed T.killed (Factor.literalConeSourceCokerMap31 Q T h hg)

def literalConeCokerInclR31 : (s.entryCok T).M →ₗ[R] (s.entryCok (C₀)).M :=
  s.descendMap T.killed (C₀).killed (Factor.literalConeCokerIncl31 Q T h hg)

def literalConeCokerBottomR31 : (s.literalShiftFreeCoh31 Q).M →ₗ[R] (s.entryCok (C₀)).M :=
  s.descendMap (Factor.literalShiftFree_killed31 Q) (C₀).killed (Factor.literalConeCokerBottom31 Q T h hg)

theorem literalConeCokerPushSquareR31 (x : (s.entryCok Q).M) :
    literalConeCokerBottomR31 s Q T h hg (literalShiftInclR31 s Q x) =
      literalConeCokerInclR31 s Q T h hg (literalConeCokerSourceR31 s Q T h hg x) :=
  Factor.literalConeCoker_pushSquare31 Q T h hg x

#print axioms literalConeCokerSourceR31
#print axioms literalConeCokerInclR31
#print axioms literalConeCokerBottomR31
#print axioms literalConeCokerPushSquareR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
