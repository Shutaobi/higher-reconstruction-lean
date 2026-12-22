import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerInclusion21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerFreeLeg21
import HigherReconstruction.FASequence

/-! The last arrow of the *given* comparison out of the
original Coker is read by the same two ordinary pushout
legs, into the actual other quotient (not the old one). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOtherQuotientThirdTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalOtherQuotientThirdTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_toOtherQuotientR21
    (a : (ℒ).ZMap Q T 0) (J' W S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (b' : J'.M →ₗ[R] W.M)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (hu : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z))
    (hr : ∀ z, bot.p (b' z) = top.p z)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z)) :
    bot.p.comp m = α.comp (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)) := by
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let b := literalStandardClosedCokerBottomR21 s a
  let q := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  let leg := top.p.comp u₀
  let p₁ := bot.p.comp m
  let p₂ := α.comp q
  have hs (x : (s.entryCok Q.down).M) :
      (0 : (s.entryCok T.down).M →ₗ[R] S'.M) (s.onLiteralClosedCoker31 a x) =
        leg (literalShiftInclR31 s Q.down x) := by
    change 0 = top.p (u₀ (literalShiftInclR31 s Q.down x))
    rw [hu x,top.zero x]
  obtain ⟨p₀,_,huniq⟩ := literalStandardClosedCoker_isPushoutR21 (M:=S'.M) s a 0 leg hs
  have h₁i (y : (s.entryCok T.down).M) : p₁ (i y) = 0 := by
    have hy : m (i y) = bot.i y := hi y
    change bot.p (m (i y)) = 0
    rw [hy]
    exact bot.zero y
  have h₁b (z : (s.literalShiftFreeCoh31 Q.down).M) : p₁ (b z) = leg z := by
    have hz : m (b z) = b' (u₀ z) - bot.i (d z) := hb z
    change bot.p (m (b z)) = top.p (u₀ z)
    rw [hz,map_sub,hr (u₀ z),bot.zero (d z),sub_zero]
  have h₂i (y : (s.entryCok T.down).M) : p₂ (i y) = 0 := by
    have hy : q (i y) = 0 := literalStandardClosedPositive_killsTestInclR21 s a y
    change α (q (i y)) = 0
    rw [hy,map_zero]
  have h₂b (z : (s.literalShiftFreeCoh31 Q.down).M) : p₂ (b z) = leg z := by
    have hz : q (b z) = literalSignedShiftQuotientR21 s Q.down z :=
      literalStandardClosedPositive_onFreeLegR21 s a z
    change α (q (b z)) = top.p (u₀ z)
    rw [hz]
    exact hα z
  exact (huniq p₁ ⟨h₁i,h₁b⟩).trans (huniq p₂ ⟨h₂i,h₂b⟩).symm

#print axioms literalStandardClosedCoker_toOtherQuotientR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
