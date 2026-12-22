import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerInclusion21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerFreeLeg21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerSignedQuotient21

/-! The actual R-linear positive Coker projection on the given
closed first arrow equals the ordinary induced pushout projection.
This uses uniqueness in the exact original square, not an
identification of a different cone or a stable triangle premise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedPositivePushoutTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedPositivePushoutTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedPositive_eqOrdinaryPushoutR21
    (a : (ℒ).ZMap Q T 0)
    (p : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R]
           (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (hi : ∀ y, p (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = 0)
    (hb : ∀ z, p (literalStandardClosedCokerBottomR21 s a z) =
                literalSignedShiftQuotientR21 s Q.down z) :
    s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) = p := by
  obtain ⟨p₀,_,hu⟩ := literalStandardClosedCoker_signedQuotient_existsUnique21 s a
  have hn : s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) = p₀ :=
    hu _ ⟨literalStandardClosedPositive_killsTestInclR21 s a,
          literalStandardClosedPositive_onFreeLegR21 s a⟩
  exact hn.trans (hu p ⟨hi,hb⟩).symm

#print axioms literalStandardClosedPositive_eqOrdinaryPushoutR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
