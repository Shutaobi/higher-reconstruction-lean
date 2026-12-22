import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerInclusion21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerFreeLeg21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21
import HigherReconstruction.FASequence

/-! With the very same two chosen comparison maps and the
representative t q = v u − 1, compute the round trip on the
original third Coker by its actual two pushout legs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalOriginalThirdRoundtripTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalOriginalThirdRoundtripTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_roundtripFactorsR21
    (a : (ℒ).ZMap Q T 0) (J' W S' : Coh R)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M) (b' : J'.M →ₗ[R] W.M)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (t : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R]
          (s.literalShiftFreeCoh31 Q.down).M)
    (ht : ∀ z, t (literalSignedShiftQuotientR21 s Q.down z) = v₀ (u₀ z) - z)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (n : W.M →ₗ[R] (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (hni : ∀ y, n (bot.i y) = s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y)
    (hnb : ∀ z, n (b' z) =
      literalStandardClosedCokerBottomR21 s a (v₀ z) +
        s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i (d (v₀ z))) :
    n.comp m - LinearMap.id =
      (literalStandardClosedCokerBottomR21 s a +
        (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i).comp d).comp
          (t.comp (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))) := by
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let b := literalStandardClosedCokerBottomR21 s a
  let p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  let j := literalShiftInclR31 s Q.down
  let q := literalSignedShiftQuotientR21 s Q.down
  let ℓ := b + i.comp d
  let leg := ℓ.comp (v₀.comp u₀ - LinearMap.id)
  let r₁ := n.comp m - LinearMap.id
  let r₂ := ℓ.comp (t.comp p)
  have hs (x : (s.entryCok Q.down).M) :
      (0 : (s.entryCok T.down).M →ₗ[R]
        (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M) (s.onLiteralClosedCoker31 a x) =
        leg (j x) := by
    have hq : q (j x) = 0 :=
      (literalSignedShiftQuotientR_eqZero21 s Q.down (j x)).mpr ⟨x,rfl⟩
    change 0 = ℓ (v₀ (u₀ (j x)) - j x)
    have htx : t (q (j x)) = v₀ (u₀ (j x)) - j x := ht (j x)
    rw [← htx,hq,map_zero,map_zero]
  obtain ⟨r₀,_,huniq⟩ := literalStandardClosedCoker_isPushoutR21 s a 0 leg hs
  have h₁i (y : (s.entryCok T.down).M) : r₁ (i y) = 0 := by
    have hm : m (i y) = bot.i y := hmi y
    have hn : n (bot.i y) = i y := hni y
    change n (m (i y)) - i y = 0
    rw [hm,hn,sub_self]
  have h₁b (z : (s.literalShiftFreeCoh31 Q.down).M) : r₁ (b z) = leg z := by
    have hm : m (b z) = b' (u₀ z) - bot.i (d z) := hmb z
    have hn₁ : n (b' (u₀ z)) = ℓ (v₀ (u₀ z)) := hnb (u₀ z)
    have hn₂ : n (bot.i (d z)) = i (d z) := hni (d z)
    have he : ℓ z = b z + i (d z) := rfl
    change n (m (b z)) - b z = ℓ (v₀ (u₀ z) - z)
    calc
      _ = (ℓ (v₀ (u₀ z)) - i (d z)) - b z := by rw [hm,map_sub,hn₁,hn₂]
      _ = ℓ (v₀ (u₀ z)) - ℓ z := by rw [he,sub_sub,add_comm (i (d z)) (b z)]
      _ = _ := (map_sub ℓ _ _).symm
  have h₂i (y : (s.entryCok T.down).M) : r₂ (i y) = 0 := by
    have hp : p (i y) = 0 := literalStandardClosedPositive_killsTestInclR21 s a y
    change ℓ (t (p (i y))) = 0
    rw [hp,map_zero,map_zero]
  have h₂b (z : (s.literalShiftFreeCoh31 Q.down).M) : r₂ (b z) = leg z := by
    have hp : p (b z) = q z := literalStandardClosedPositive_onFreeLegR21 s a z
    have htz : t (q z) = v₀ (u₀ z) - z := ht z
    change ℓ (t (p (b z))) = ℓ (v₀ (u₀ z) - z)
    rw [hp,htz]
  exact (huniq r₁ ⟨h₁i,h₁b⟩).trans (huniq r₂ ⟨h₂i,h₂b⟩).symm

#print axioms literalStandardClosedCoker_roundtripFactorsR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
