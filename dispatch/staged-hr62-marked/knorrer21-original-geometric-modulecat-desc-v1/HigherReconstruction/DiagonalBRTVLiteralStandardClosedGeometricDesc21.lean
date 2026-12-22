import HigherReconstruction.DiagonalBRTVLiteralStandardClosedGeometricModuleCatPushout21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerPushoutCompare21

/-! Compare the categorical desc of (zero, qΣ) with the already-read
positive Coker projection. Both restrictions are those of the same
original ModuleCat pushout, with the original signed shift quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedDescTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedDescTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private abbrev literalStandardClosedCokerDescZero21 :
    ModuleCat.of R (s.entryCok T.down).M ⟶
      ModuleCat.of R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M :=
  ModuleCat.ofHom (0 : (s.entryCok T.down).M →ₗ[R]
    (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)

private theorem literalStandardClosedCokerDescSquare21 (a : (ℒ).ZMap Q T 0) :
    ModuleCat.ofHom (s.onLiteralClosedCoker31 a) ≫
      literalStandardClosedCokerDescZero21 s (Q := Q) (T := T) =
    ModuleCat.ofHom (literalShiftInclR31 s Q.down) ≫
      ModuleCat.ofHom (literalSignedShiftQuotientR21 s Q.down) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ((literalSignedShiftQuotientR_eqZero21 s Q.down
    (literalShiftInclR31 s Q.down x)).mpr ⟨x,rfl⟩).symm

def literalStandardClosedCokerModuleCatDesc21 (a : (ℒ).ZMap Q T 0) :
    ModuleCat.of R (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M ⟶
      ModuleCat.of R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M :=
  (literalStandardClosedCoker_isModuleCatPushout21 s a).desc
    (literalStandardClosedCokerDescZero21 s (Q := Q) (T := T))
    (ModuleCat.ofHom (literalSignedShiftQuotientR21 s Q.down))
    (literalStandardClosedCokerDescSquare21 s a)

private theorem moduleCatDesc_readCompPoint21 {B C D : ModuleCat.{u} R}
    {i : B ⟶ C} {p : C ⟶ D} {l : B ⟶ D} (e : i ≫ p = l) (x : B) :
    p.hom (i.hom x) = l.hom x :=
  congrArg (fun m : B ⟶ D => m.hom x) e

theorem literalStandardClosedPositive_eqModuleCatDesc21 (a : (ℒ).ZMap Q T 0) :
    ModuleCat.ofHom (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)) =
      literalStandardClosedCokerModuleCatDesc21 s a := by
  let h := literalStandardClosedCoker_isModuleCatPushout21 s a
  have hleft := h.inl_desc
    (literalStandardClosedCokerDescZero21 s (Q := Q) (T := T))
    (ModuleCat.ofHom (literalSignedShiftQuotientR21 s Q.down))
    (literalStandardClosedCokerDescSquare21 s a)
  have hright := h.inr_desc
    (literalStandardClosedCokerDescZero21 s (Q := Q) (T := T))
    (ModuleCat.ofHom (literalSignedShiftQuotientR21 s Q.down))
    (literalStandardClosedCokerDescSquare21 s a)
  apply ModuleCat.hom_ext
  refine literalStandardClosedPositive_eqOrdinaryPushoutR21 s a
    (literalStandardClosedCokerModuleCatDesc21 s a).hom ?_ ?_
  · intro y
    exact moduleCatDesc_readCompPoint21 hleft y
  · intro z
    exact moduleCatDesc_readCompPoint21 hright z

#print axioms literalStandardClosedCokerModuleCatDesc21
#print axioms literalStandardClosedPositive_eqModuleCatDesc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
