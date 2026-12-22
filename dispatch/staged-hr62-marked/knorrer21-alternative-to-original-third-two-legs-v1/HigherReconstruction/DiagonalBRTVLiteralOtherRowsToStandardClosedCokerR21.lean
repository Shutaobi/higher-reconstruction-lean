import HigherReconstruction.DiagonalBRTVLiteralOtherSuspensionOrdinaryPushout21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21

/-! The ordinary map out of the given other third Coker is
uniquely determined by its own two legs, with the same single
stable-head correction and the same reverse free leg v. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOtherToOriginalRowsTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalOtherToOriginalRowsTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOtherRows_toStandardClosedCokerR21
    (a : (ℒ).ZMap Q T 0) (J' W S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (b' : J'.M →ₗ[R] W.M)
    (hl : ∀ x, bot.i (g x) = b' (top.i x))
    (hr : ∀ z, bot.p (b' z) = top.p z)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down))
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hv : ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x) :
    ∃! n : W.M →ₗ[R] (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M,
      (∀ y, n (bot.i y) = s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) ∧
      (∀ z, n (b' z) =
        literalStandardClosedCokerBottomR21 s a (v₀ z) +
          s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i (d (v₀ z))) := by
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let b := literalStandardClosedCokerBottomR21 s a
  let j := literalShiftInclR31 s Q.down
  let leg := (b + i.comp d).comp v₀
  have hL (x : (s.entryCok Q.down).M) : i (g x) = leg (top.i x) := by
    have hx : g x - s.onLiteralClosedCoker31 a x = d (j x) := LinearMap.congr_fun hd x
    have hx' : s.onLiteralClosedCoker31 a x + d (j x) = g x :=
      (add_comm _ _).trans (sub_eq_iff_eq_add.mp hx).symm
    have hv₁ : v₀ (top.i x) = j x := hv x
    have hb₁ : b (j x) = i (s.onLiteralClosedCoker31 a x) :=
      literalStandardClosedCoker_pushSquareR21 s a x
    change i (g x) = b (v₀ (top.i x)) + i (d (v₀ (top.i x)))
    rw [hv₁,hb₁,← map_add,hx']
  exact literalOtherSuspension_ordinaryPushoutR21 s Q T J' W S' top bot g b' hl hr i leg hL

#print axioms literalOtherRows_toStandardClosedCokerR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
