import HigherReconstruction.DiagonalBRTVActualEPCoherentNativeNaturalIso31

/-! The inverse placement now reads the very ordinary arrow of
the same literal cokernel via naturality on all coherent modules.
The component readback pins the same isomorphism as the core. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300
private abbrev epNatReadLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epNatReadLiteralTable31 k F
local notation "E" => actualSYReferenceSecondEquiv31 k s hCW
local notation "G" => actualSYCoherentProjectionFunctor31 k (R:=R)

def EPActualCokerNativeSecond_closedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ⟶
      (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨T⟩ :=
  (EPActualCokerIntoNativeSecond31 k s a hCW).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem EPActualCokerNativeSecond_mapRead31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    EPActualCokerNativeSecond_closedMap31 k s a hCW x =
      ((G) ⋙ (E).inverse).map (typedLiteralCoherentCokerMap31 k s x) :=
  congrArg ((E).inverse.map (X:=(G).obj (typedLiteralCokerCoherent31 k s Q))
    (Y:=(G).obj (typedLiteralCokerCoherent31 k s T))) (typedLiteralSYCokerMap_read31 k s a x)

theorem EPActualCokerNativeSecond_objIso_homRead31 (Q : Z2.Label F) :
    HEq ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))
      (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom := rfl

theorem EPActualCokerNativeSecond_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=SecondDerived31 R)
      (EPActualCokerNativeSecond_closedMap31 k s a hCW x)
      ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))
      ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s T))
      (typedLiteralNativeCokerMap31 k s x) := by
  let j := EPActualCoherentNativeSecondIso31 k s hCW
  let f := typedLiteralCoherentCokerMap31 k s x
  have e := EPActualCokerNativeSecond_mapRead31 k s a hCW x
  exact actualArrowSquare_naturality31 (C:=OriginalCohCat31 R) j f e

#print axioms EPActualCokerNativeSecond_mapRead31
#print axioms EPActualCokerNativeSecond_objIso_homRead31
#print axioms EPActualCokerNativeSecond_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
