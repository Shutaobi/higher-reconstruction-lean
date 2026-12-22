import HigherReconstruction.DiagonalBRTVLiteralOtherSuspensionOrdinaryPushout21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerInclusion21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerFreeLeg21

/-! The given reverse comparison's two ordinary legs force
its last square in the original signed Coker. The previously
chosen β is used with its actual q′ read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOtherToOriginalQuotientTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalOtherToOriginalQuotientTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOtherRows_toStandardClosedQuotientR21
    (a : (ℒ).ZMap Q T 0) (J' W S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (b' : J'.M →ₗ[R] W.M)
    (hl : ∀ x, bot.i (g x) = b' (top.i x))
    (hr : ∀ z, bot.p (b' z) = top.p z)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (hβ : ∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z))
    (n : W.M →ₗ[R] (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M)
    (hi : ∀ y, n (bot.i y) = s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y)
    (hb : ∀ z, n (b' z) =
      literalStandardClosedCokerBottomR21 s a (v₀ z) +
        s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i (d (v₀ z))) :
    (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)).comp n =
      β.comp bot.p := by
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let b := literalStandardClosedCokerBottomR21 s a
  let p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  let q := literalSignedShiftQuotientR21 s Q.down
  let leg := q.comp v₀
  let p₁ := p.comp n
  let p₂ := β.comp bot.p
  have hs (x : (s.entryCok Q.down).M) :
      (0 : (s.entryCok T.down).M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
        (g x) = leg (top.i x) := by
    change 0 = q (v₀ (top.i x))
    have hqx : β (top.p (top.i x)) = q (v₀ (top.i x)) := hβ (top.i x)
    rw [← hqx,top.zero x,map_zero]
  obtain ⟨p₀,_,huniq⟩ :=
    literalOtherSuspension_ordinaryPushoutR21 s Q T J' W S' top bot g b' hl hr 0 leg hs
  have h₁i (y : (s.entryCok T.down).M) : p₁ (bot.i y) = 0 := by
    have hy : n (bot.i y) = i y := hi y
    have hpy : p (i y) = 0 := literalStandardClosedPositive_killsTestInclR21 s a y
    change p (n (bot.i y)) = 0
    rw [hy,hpy]
  have h₁b (z : J'.M) : p₁ (b' z) = leg z := by
    have hz : n (b' z) = b (v₀ z) + i (d (v₀ z)) := hb z
    have hpB : p (b (v₀ z)) = q (v₀ z) := literalStandardClosedPositive_onFreeLegR21 s a (v₀ z)
    have hpI : p (i (d (v₀ z))) = 0 := literalStandardClosedPositive_killsTestInclR21 s a (d (v₀ z))
    change p (n (b' z)) = q (v₀ z)
    rw [hz,map_add,hpB,hpI,add_zero]
  have h₂i (y : (s.entryCok T.down).M) : p₂ (bot.i y) = 0 := by
    change β (bot.p (bot.i y)) = 0
    rw [bot.zero y,map_zero]
  have h₂b (z : J'.M) : p₂ (b' z) = leg z := by
    change β (bot.p (b' z)) = q (v₀ z)
    rw [hr z]
    exact hβ z
  exact (huniq p₁ ⟨h₁i,h₁b⟩).trans (huniq p₂ ⟨h₂i,h₂b⟩).symm

#print axioms literalOtherRows_toStandardClosedQuotientR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
