import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierBox31

/-! Read the four fields of the strictly transported native square
back as the very functor/object-isomorphisms of the core placement.
These are typed reduction identities, independently of equivalence
or faithfulness assumptions on literal matrix factorizations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300
private abbrev epReadBoxLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epReadBoxLiteralTable31 k F

def EPActualCokerNativeSecond_closedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ⟶
      (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨T⟩ :=
  (EPActualCokerIntoNativeSecond31 k s a hCW).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem EPActualCokerNativeSecond_box_top31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    HEq (EPActualCokerNativeSecondBox31 k s a hCW x).top
      (EPActualCokerNativeSecond_closedMap31 k s a hCW x) := rfl

theorem EPActualCokerNativeSecond_box_left31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    HEq (EPActualCokerNativeSecondBox31 k s a hCW x).left
      (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom := rfl

theorem EPActualCokerNativeSecond_box_right31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    HEq (EPActualCokerNativeSecondBox31 k s a hCW x).right
      (EPActualCokerNativeSecond_objIso31 k s a hCW T).hom := rfl

theorem EPActualCokerNativeSecond_box_bottom31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    HEq (EPActualCokerNativeSecondBox31 k s a hCW x).bot
      (typedLiteralNativeCokerMap31 k s x) := rfl

#print axioms EPActualCokerNativeSecond_box_top31
#print axioms EPActualCokerNativeSecond_box_left31
#print axioms EPActualCokerNativeSecond_box_right31
#print axioms EPActualCokerNativeSecond_box_bottom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
