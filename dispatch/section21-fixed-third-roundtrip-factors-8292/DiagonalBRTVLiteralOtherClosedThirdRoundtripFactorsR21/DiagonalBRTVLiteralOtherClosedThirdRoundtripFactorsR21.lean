import HigherReconstruction.DiagonalBRTVLiteralOtherSuspensionOrdinaryPushout21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21

/-! With the very same two chosen comparisons and the read
t′ q′ = u v − 1, compute their other round trip on the exact
alternative third point via its own two ordinary legs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOtherThirdRoundtripTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalOtherThirdRoundtripTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOtherRows_roundtripFactorsR21
    (a : (ℒ).ZMap Q T 0) (J' W S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (b' : J'.M →ₗ[R] W.M)
    (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (t' : S'.M →ₗ[R] J'.M)
    (ht' : ∀ z, t' (top.p z) = u₀ (v₀ z) - z)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (n : W.M →ₗ[R] (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (hni : ∀ y, n (bot.i y) = s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y)
    (hnb : ∀ z, n (b' z) =
      literalStandardClosedCokerBottomR21 s a (v₀ z) +
        s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i (d (v₀ z))) :
    m.comp n - LinearMap.id = b'.comp (t'.comp bot.p) := by
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let b := literalStandardClosedCokerBottomR21 s a
  let leg := b'.comp (u₀.comp v₀ - LinearMap.id)
  let r₁ := m.comp n - LinearMap.id
  let r₂ := b'.comp (t'.comp bot.p)
  have hs (x : (s.entryCok Q.down).M) :
      (0 : (s.entryCok T.down).M →ₗ[R] W.M) (g x) = leg (top.i x) := by
    change 0 = b' (u₀ (v₀ (top.i x)) - top.i x)
    rw [← ht' (top.i x),top.zero x,map_zero,map_zero]
  obtain ⟨r₀,_,huniq⟩ :=
    literalOtherSuspension_ordinaryPushoutR21 s Q T J' W S' top bot g b' hl hr 0 leg hs
  have h₁i (y : (s.entryCok T.down).M) : r₁ (bot.i y) = 0 := by
    have hm : m (i y) = bot.i y := hmi y
    have hn : n (bot.i y) = i y := hni y
    change m (n (bot.i y)) - bot.i y = 0
    rw [hn,hm,sub_self]
  have h₁b (z : J'.M) : r₁ (b' z) = leg z := by
    have hn : n (b' z) = b (v₀ z) + i (d (v₀ z)) := hnb z
    have hm₁ : m (b (v₀ z)) = b' (u₀ (v₀ z)) - bot.i (d (v₀ z)) := hmb (v₀ z)
    have hm₂ : m (i (d (v₀ z))) = bot.i (d (v₀ z)) := hmi (d (v₀ z))
    change m (n (b' z)) - b' z = b' (u₀ (v₀ z) - z)
    calc
      _ = (b' (u₀ (v₀ z)) - bot.i (d (v₀ z)) + bot.i (d (v₀ z))) - b' z := by
        rw [hn,map_add,hm₁,hm₂]
      _ = b' (u₀ (v₀ z)) - b' z := by rw [sub_add_cancel]
      _ = _ := (map_sub b' _ _).symm
  have h₂i (y : (s.entryCok T.down).M) : r₂ (bot.i y) = 0 := by
    change b' (t' (bot.p (bot.i y))) = 0
    rw [bot.zero y,map_zero,map_zero]
  have h₂b (z : J'.M) : r₂ (b' z) = leg z := by
    change b' (t' (bot.p (b' z))) = b' (u₀ (v₀ z) - z)
    rw [hr z,ht' z]
  exact (huniq r₁ ⟨h₁i,h₁b⟩).trans (huniq r₂ ⟨h₂i,h₂b⟩).symm

#print axioms literalOtherRows_roundtripFactorsR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
