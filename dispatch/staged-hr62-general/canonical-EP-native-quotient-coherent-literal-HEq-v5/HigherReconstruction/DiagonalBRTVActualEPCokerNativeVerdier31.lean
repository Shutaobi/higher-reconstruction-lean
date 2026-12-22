import HigherReconstruction.DiagonalBRTVActualEPCokerCoherentArrowTypes31

/-! The two same-arrow readbacks are definitional, separately from
naturality. Thus neither an isomorphism of abstract object labels nor
a differently chosen derived projection is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epLiteralNativeReadTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epLiteralNativeReadTable31 k F

def EPActualCokerNativeSecond_closedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ⟶
      (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨T⟩ :=
  (EPActualCokerIntoNativeSecond31 k s a hCW).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem EPActualCokerNativeSecond_literalMap_same31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    HEq (EPActualCokerNativeSecond_closedMap31 k s a hCW x)
      (EPActualCokerNativeSecond_typedMap31 k s hCW x) :=
  @HEq.rfl _ (EPActualCokerNativeSecond_closedMap31 k s a hCW x)

theorem EPActualCokerNativeSecond_objIso_homRead31 (Q : Z2.Label F) :
    HEq ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))
      (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom :=
  @HEq.rfl _ ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))

#print axioms EPActualCokerNativeSecond_literalMap_same31
#print axioms EPActualCokerNativeSecond_objIso_homRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
