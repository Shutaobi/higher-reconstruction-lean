import HigherReconstruction.DiagonalBRTVLiteralStandardClosedGeometricModuleCatPushout21

/-! The ordinary third vertex is canonical among ModuleCat pushouts
of the same original span C(a), j_Q. The following isomorphism fixes
both legs. It is not a comparison with an arbitrary stable triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory CategoryTheory.Limits
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedThirdPointTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedThirdPointTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R (s.entryCok T.down).M ⟶ W}
variable {bW : ModuleCat.of R (s.literalShiftFreeCoh31 Q.down).M ⟶ W}

def literalStandardClosedCokerThirdPointIso21 (a : (ℒ).ZMap Q T 0)
    (hW : IsPushout (ModuleCat.ofHom (s.onLiteralClosedCoker31 a))
      (ModuleCat.ofHom (literalShiftInclR31 s Q.down)) iW bW) :
    ModuleCat.of R (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M ≅ W :=
  (literalStandardClosedCoker_isModuleCatPushout21 s a).isoIsPushout _ _ hW

theorem literalStandardClosedCokerThirdPointIso_legs21 (a : (ℒ).ZMap Q T 0)
    (hW : IsPushout (ModuleCat.ofHom (s.onLiteralClosedCoker31 a))
      (ModuleCat.ofHom (literalShiftInclR31 s Q.down)) iW bW) :
    ModuleCat.ofHom (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i) ≫
        (literalStandardClosedCokerThirdPointIso21 s a hW).hom = iW ∧
      ModuleCat.ofHom (literalStandardClosedCokerBottomR21 s a) ≫
        (literalStandardClosedCokerThirdPointIso21 s a hW).hom = bW := by
  let h := literalStandardClosedCoker_isModuleCatPushout21 s a
  exact ⟨IsColimit.comp_coconePointUniqueUpToIso_hom h.isColimit hW.isColimit WalkingSpan.left,
    IsColimit.comp_coconePointUniqueUpToIso_hom h.isColimit hW.isColimit WalkingSpan.right⟩

#print axioms literalStandardClosedCokerThirdPointIso21
#print axioms literalStandardClosedCokerThirdPointIso_legs21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
