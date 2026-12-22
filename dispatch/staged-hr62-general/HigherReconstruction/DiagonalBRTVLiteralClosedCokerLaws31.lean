import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The original literal closed cokernel arrows preserve the true
literal unit and composition before any localization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T U : Z2.Label F}
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev cokerLawTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => cokerLawTable31 F

def literalClosedUnit31 (Q : Z2.Label F) : (ℒ).ZMap Q Q 0 :=
  ⟨(ℒ).id Q,(ℒ).closed Q⟩

theorem onLiteralClosedCoker_unit31 (Q : Z2.Label F) :
    s.onLiteralClosedCoker31 (literalClosedUnit31 Q) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective x
  rw [onLiteralClosedCoker_mk31]
  have h : Z2.literalZeroBlock31 (algebraMap k (P k I)) (literalClosedUnit31 Q).val 0 z = z := by
    apply Subtype.ext
    change (Z2.raw (algebraMap k (P k I)) ((ℒ).id Q)).mulVec z.val = z.val
    rw [Z2.entry_id,Matrix.one_mulVec]
  exact congrArg (LinearMap.range Q.down.d₁).mkQ h

theorem onLiteralClosedCoker_comp31 (x : (ℒ).ZMap Q T 0) (y : (ℒ).ZMap T U 0) :
    s.onLiteralClosedCoker31 ((ℒ).zcomp (zero_add (0:ℤ)) y x) =
      (s.onLiteralClosedCoker31 y).comp (s.onLiteralClosedCoker31 x) := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective w
  rw [LinearMap.comp_apply,onLiteralClosedCoker_mk31,onLiteralClosedCoker_mk31,
    onLiteralClosedCoker_mk31]
  have h : Z2.literalZeroBlock31 (algebraMap k (P k I)) ((ℒ).zcomp (zero_add (0:ℤ)) y x).val 0 z =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) y.val 0
        (Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 z) := by
    apply Subtype.ext
    change (Z2.raw (algebraMap k (P k I)) ((ℒ).m (zero_add (0:ℤ)) y.val x.val)).mulVec z.val =
      (Z2.raw (algebraMap k (P k I)) y.val).mulVec
        ((Z2.raw (algebraMap k (P k I)) x.val).mulVec z.val)
    rw [Z2.entry_mul,Matrix.mulVec_mulVec]
  exact congrArg (LinearMap.range U.down.d₁).mkQ h

#print axioms onLiteralClosedCoker_unit31
#print axioms onLiteralClosedCoker_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
