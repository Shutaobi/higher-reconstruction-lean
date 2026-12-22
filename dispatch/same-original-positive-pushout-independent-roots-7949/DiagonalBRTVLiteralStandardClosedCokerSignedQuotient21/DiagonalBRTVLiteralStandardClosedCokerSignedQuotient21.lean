import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21

/-! The ordinary pushout on the exact original closed arrow has a
unique quotient arrow to the actual signed suspension Coker. Its
two values are zero on the actual Test inclusion and the original
signed shift quotient on the original free middle module. This
does not identify a native connecting cycle with that quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardCokerQuotientTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardCokerQuotientTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_signedQuotient_existsUnique21
    (a : (ℒ).ZMap Q T 0) :
    ∃! p : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R]
              (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M,
      (∀ y, p (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = 0) ∧
      (∀ z, p (literalStandardClosedCokerBottomR21 s a z) = literalSignedShiftQuotientR21 s Q.down z) := by
  let zmap : (s.entryCok T.down).M →ₗ[R]
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M := 0
  let q := literalSignedShiftQuotientR21 s Q.down
  have h : ∀ x, zmap (s.onLiteralClosedCoker31 a x) = q (literalShiftInclR31 s Q.down x) :=
    fun x => ((literalSignedShiftQuotientR_eqZero21 s Q.down
      (literalShiftInclR31 s Q.down x)).mpr ⟨x,rfl⟩).symm
  exact literalStandardClosedCoker_isPushoutR21 s a zmap q h

theorem literalStandardClosedCoker_signedQuotient_surjective21
    (a : (ℒ).ZMap Q T 0)
    (p : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R]
              (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (h : ∀ z, p (literalStandardClosedCokerBottomR21 s a z) = literalSignedShiftQuotientR21 s Q.down z) :
    Function.Surjective p := by
  intro y
  obtain ⟨z,hz⟩ := literalSignedShiftQuotientR_surjective21 s Q.down y
  exact ⟨literalStandardClosedCokerBottomR21 s a z,(h z).trans hz⟩

#print axioms literalStandardClosedCoker_signedQuotient_existsUnique21
#print axioms literalStandardClosedCoker_signedQuotient_surjective21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
