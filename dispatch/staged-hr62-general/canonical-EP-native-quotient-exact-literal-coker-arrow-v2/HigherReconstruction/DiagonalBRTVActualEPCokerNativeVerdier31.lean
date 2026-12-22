import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierCore31
import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! The native placement of the literal cokernel reads the actual
ordinary cokernel arrow, not merely the two chosen labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epArrowLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epArrowLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)

def EPActualCokerNativeSecond_closedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ⟶
      (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨T⟩ :=
  (EPActualCokerIntoNativeSecond31 k s a hCW).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem EPActualCokerNativeSecond_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=SecondDerived31 R)
      (EPActualCokerNativeSecond_closedMap31 k s a hCW x)
      (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom
      (EPActualCokerNativeSecond_objIso31 k s a hCW T).hom
      (typedLiteralNativeCokerMap31 k s x) := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let j := actualSYReferenceSecondFunctor_coherentIso31 k (R:=R)
  let A : OriginalCohCat31 R := typedLiteralCokerCoherent31 k s Q
  let B : OriginalCohCat31 R := typedLiteralCokerCoherent31 k s T
  let AQ : SecondDerived31 R := (typedCoherentSecond31 R).obj A
  let BQ : SecondDerived31 R := (typedCoherentSecond31 R).obj B
  let AS : Table.OriginalHZeroObj31 (S).model.dg := (actualSYCoherentProjectionFunctor31 k).obj A
  let BS : Table.OriginalHZeroObj31 (S).model.dg := (actualSYCoherentProjectionFunctor31 k).obj B
  let f : AQ ⟶ BQ := typedLiteralNativeCokerMap31 k s x
  let g : AS ⟶ BS := typedLiteralSYCokerMap31 k s x
  let l : AS ⟶ E.functor.obj AQ := j.inv.app A
  let r : BS ⟶ E.functor.obj BQ := j.inv.app B
  have pre : actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (S).model.dg)
      g l r (E.functor.map f) := typedLiteralSYCoker_invNaturality31 k s a x
  have post : actualArrowSquare31 (D:=SecondDerived31 R)
      (E.inverse.map g)
      (E.inverse.map l ≫ E.unitIso.inv.app AQ)
      (E.inverse.map r ≫ E.unitIso.inv.app BQ) f :=
    actualArrowSquare_whiskerBack31 (A:=AQ) (B:=BQ) (X:=AS) (Y:=BS) E f g l r pre
  exact post

#print axioms EPActualCokerNativeSecond_closedMap31
#print axioms EPActualCokerNativeSecond_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
