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

def EPActualCokerNativeSecond_typedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    ((G) ⋙ (E).inverse).obj (typedLiteralCokerCoherent31 k s Q) ⟶
      ((G) ⋙ (E).inverse).obj (typedLiteralCokerCoherent31 k s T) :=
  (E).inverse.map (typedLiteralSYCokerMap31 k s x)

theorem EPActualCokerNativeSecond_mapRead31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    EPActualCokerNativeSecond_typedMap31 k s hCW x =
      ((G) ⋙ (E).inverse).map (typedLiteralCoherentCokerMap31 k s x) :=
  congrArg ((E).inverse.map (X:=(G).obj (typedLiteralCokerCoherent31 k s Q))
    (Y:=(G).obj (typedLiteralCokerCoherent31 k s T))) (typedLiteralSYCokerMap_read31 k s a x)

theorem EPActualCokerNativeSecond_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=SecondDerived31 R)
      (EPActualCokerNativeSecond_typedMap31 k s hCW x)
      ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s Q))
      ((EPActualCoherentNativeSecondIso31 k s hCW).hom.app (typedLiteralCokerCoherent31 k s T))
      (typedLiteralNativeCokerMap31 k s x) :=
  actualArrowSquare_naturality31 (C:=OriginalCohCat31 R)
    (EPActualCoherentNativeSecondIso31 k s hCW)
    (typedLiteralCoherentCokerMap31 k s x) (EPActualCokerNativeSecond_mapRead31 k s a hCW x)

#print axioms EPActualCokerNativeSecond_typedMap31
#print axioms EPActualCokerNativeSecond_mapRead31
#print axioms EPActualCokerNativeSecond_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
