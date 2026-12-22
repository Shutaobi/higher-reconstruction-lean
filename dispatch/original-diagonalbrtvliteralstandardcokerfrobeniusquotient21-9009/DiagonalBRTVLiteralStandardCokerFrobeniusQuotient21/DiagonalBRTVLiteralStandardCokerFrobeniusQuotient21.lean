import HigherReconstruction.DiagonalBRTVLiteralStandardCokerFrobeniusExtension21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftQuotientNatural21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerInclusion21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerFreeLeg21

/-! Compute the ordinary quotient of the very same extension into the
free middle. Testing on the two actual pushout legs identifies it with
Coker of the original signed suspension arrow. This is the unsigned
quotient comparison; it makes no convention about a stable triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCokerFrobeniusQuotient21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (w : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M) :
    literalSignedShiftQuotientR21 s T.down
      ((literalStandardClosedCokerFrobeniusExtension21 s a).val w) =
    s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) w) := by
  let e := literalStandardClosedCokerFrobeniusExtension21 s a
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let b := literalStandardClosedCokerBottomR21 s a
  let p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  let d := s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
  let q := literalSignedShiftQuotientR21 s T.down
  let q₀ := literalSignedShiftQuotientR21 s Q.down
  let S := s.entryCok (Factor.literalSuspendFactor31 T.down)
  let r := d.comp q₀
  let z : (s.entryCok T.down).M →ₗ[R] S.M := 0
  have hs (x : (s.entryCok Q.down).M) :
      z (s.onLiteralClosedCoker31 a x) = r (literalShiftInclR31 s Q.down x) := by
    have hx : q₀ (literalShiftInclR31 s Q.down x) = 0 :=
      (literalSignedShiftQuotientR_eqZero21 s Q.down _).mpr ⟨x,rfl⟩
    change 0 = d (q₀ (literalShiftInclR31 s Q.down x))
    rw [hx,map_zero]
  obtain ⟨d₀,_,hd₀⟩ := literalStandardClosedCoker_isPushoutR21 s a z r hs
  have he : q.comp e.val = d₀ := by
    refine hd₀ _ ⟨?_,?_⟩
    · intro y
      change q (e.val (i y)) = 0
      have hy : q (literalShiftInclR31 s T.down y) = 0 :=
        (literalSignedShiftQuotientR_eqZero21 s T.down _).mpr ⟨y,rfl⟩
      exact (congrArg (fun v => q v) (e.property.1 y)).trans hy
    · intro t
      change q (e.val (b t)) = r t
      exact (congrArg (fun v => q v) (e.property.2 t)).trans
        (literalSignedShiftQuotient_closedOddMap_natural21 s a t)
  have hp : d.comp p = d₀ := by
    refine hd₀ _ ⟨?_,?_⟩
    · intro y
      change d (p (i y)) = 0
      rw [literalStandardClosedPositive_killsTestInclR21 s a y,map_zero]
    · intro t
      change d (p (b t)) = r t
      exact congrArg (fun v => d v) (literalStandardClosedPositive_onFreeLegR21 s a t)
  exact LinearMap.congr_fun (he.trans hp.symm) w

#print axioms literalStandardClosedCokerFrobeniusQuotient21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
