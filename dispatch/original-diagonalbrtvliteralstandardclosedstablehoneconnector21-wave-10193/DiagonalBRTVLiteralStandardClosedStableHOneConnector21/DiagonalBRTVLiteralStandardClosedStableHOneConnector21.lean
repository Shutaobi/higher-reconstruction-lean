import HigherReconstruction.DiagonalBRTVLiteralCokerStableHOneEquiv31
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCycle21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedGeometricDesc21

/-! The exact native degree-one connector for the original standard
cone reads in stable MCM Hom as the class of its literal Frobenius
pushout projection (the desc of 0 and q_Q with original J_Q).
This is a same-arrow comparison, not a proof of geometric Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
open DiagonalClasses (cls)
universe u
variable {k I : Type u} [Field k] {F : P k I} {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
private abbrev literalPushoutConnTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "LC" => literalPushoutConnTable21 F
local notation "Cc" => literalStandardConeOfClosed21 φ₀
local notation "sHom" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.StableHom
local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalPushoutConnCycle21 (a : (LC).ZMap Q T 0) :
    (LC).ZMap (Cc a) Q (0+1) :=
  literalConeConnectingCycle31 φ₀ Q.down T.down
    (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a)

private theorem literalPushoutConn_nativeRead21 (a : (LC).ZMap Q T 0) :
    actualNativeTestConnectingClass31 (literalStandardTestOfClosed21 φ₀ a)
      (literalStandardTestOfClosed_represents21 φ₀ a) =
      cls ((LC).hom (Cc a) Q) (0+1) (literalPushoutConnCycle21 a) := by
  rcases Q with ⟨q⟩
  rcases T with ⟨t⟩
  exact literalConeConnectingClass_exact31 φ₀ q t
    (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a)

variable {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R] [Fintype I]
  (s : Fibre k R F)

theorem literalStandardClosedConnectingClass_stablePositive21 (aAff : Affine F)
    (a : (LC).ZMap Q T 0) :
    literalCokerStableHOneEquiv31 s aAff (Cc a) Q
      (actualNativeTestConnectingClass31 (literalStandardTestOfClosed21 φ₀ a)
        (literalStandardTestOfClosed_represents21 φ₀ a)) =
      literalCokerThroughOnCycles31 s (literalStandardClosedPositiveCycle21 φ₀ a) := by
  let C : Z2.Label F := Cc a
  let S : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 Q.down)
  let E : (LC).Hom C Q 1 → sHom R (s.entryCok C.down).M (s.entryCok S.down).M :=
    literalCokerStableHOneEquiv31 s aAff C Q
  let z : (LC).ZMap C Q (0+1) := literalPushoutConnCycle21 a
  have hn : actualNativeTestConnectingClass31 (literalStandardTestOfClosed21 φ₀ a)
      (literalStandardTestOfClosed_represents21 φ₀ a) = cls ((LC).hom C Q) (0+1) z :=
    literalPushoutConn_nativeRead21 a
  have hp : literalPostcomposeSignedSuspension31 φ₀ Q.down C z =
      literalStandardClosedPositiveCycle21 φ₀ a := rfl
  exact (congrArg E hn).trans
    ((literalCokerStableHOneEquiv_class31 s aAff C Q z).trans
      (congrArg (fun w : (LC).ZMap C S 0 => literalCokerThroughOnCycles31 s w) hp))

theorem literalStandardClosedConnectingClass_stablePushoutDesc21 (aAff : Affine F)
    (a : (LC).ZMap Q T 0) :
    literalCokerStableHOneEquiv31 s aAff (Cc a) Q
      (actualNativeTestConnectingClass31 (literalStandardTestOfClosed21 φ₀ a)
        (literalStandardTestOfClosed_represents21 φ₀ a)) =
      (sNulls R (s.entryCok (Cc a).down).M
        (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M).mkQ
        (literalStandardClosedCokerModuleCatDesc21 s a).hom := by
  let C := s.entryCok (Cc a).down
  let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let p := literalStandardClosedPositiveCycle21 φ₀ a
  let N : Submodule R (C.M →ₗ[R] S.M) := sNulls R C.M S.M
  have h : s.onLiteralClosedCoker31 p = (literalStandardClosedCokerModuleCatDesc21 s a).hom :=
    congrArg (fun f : ModuleCat.of R C.M ⟶ ModuleCat.of R S.M => f.hom)
      (literalStandardClosedPositive_eqModuleCatDesc21 s a)
  have hq : literalCokerThroughOnCycles31 s p =
      N.mkQ (literalStandardClosedCokerModuleCatDesc21 s a).hom :=
    congrArg (fun f : C.M →ₗ[R] S.M => N.mkQ f) h
  exact (literalStandardClosedConnectingClass_stablePositive21 s aAff a).trans hq

#print axioms literalStandardClosedConnectingClass_stablePositive21
#print axioms literalStandardClosedConnectingClass_stablePushoutDesc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
