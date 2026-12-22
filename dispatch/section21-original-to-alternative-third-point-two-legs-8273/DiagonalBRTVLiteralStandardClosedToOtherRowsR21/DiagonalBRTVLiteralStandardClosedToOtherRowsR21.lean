import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21
import HigherReconstruction.FASequence

/-! On the fixed original closed Coker and the very other pair
of rows, apply the ordinary pushout UMP with its two actual
legs. The given correction d uses the original j_Q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOtherRowsThirdTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalOtherRowsThirdTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_toOtherRowsR21
    (a : (ℒ).ZMap Q T 0) (J' W S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (b' : J'.M →ₗ[R] W.M)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down))
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (hu : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (hl : ∀ x, bot.i (g x) = b' (top.i x)) :
    ∃! m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M,
      (∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y) ∧
      (∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z)) := by
  let j := literalShiftInclR31 s Q.down
  let leg := b'.comp u₀ - bot.i.comp d
  have hL (x : (s.entryCok Q.down).M) :
      bot.i (s.onLiteralClosedCoker31 a x) = leg (j x) := by
    have hx : g x - s.onLiteralClosedCoker31 a x = d (j x) := LinearMap.congr_fun hd x
    have hx' : g x - d (j x) = s.onLiteralClosedCoker31 a x :=
      sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hx).trans (add_comm _ _))
    have hu₀ : u₀ (j x) = top.i x := hu x
    change bot.i (s.onLiteralClosedCoker31 a x) = b' (u₀ (j x)) - bot.i (d (j x))
    rw [hu₀,← hl x,← map_sub,hx']
  exact literalStandardClosedCoker_isPushoutR21 (M:=W.M) s a bot.i leg hL

#print axioms literalStandardClosedCoker_toOtherRowsR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
