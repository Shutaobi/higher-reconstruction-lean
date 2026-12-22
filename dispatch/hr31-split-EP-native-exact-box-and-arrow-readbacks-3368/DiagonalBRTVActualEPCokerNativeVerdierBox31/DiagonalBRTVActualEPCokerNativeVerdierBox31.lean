import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierCore31
import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! Box the exact native arrow square with its four actual endpoints
before specializing Lean's transport. The fields are ordinary arrows
in the original derived/perfect quotient; the box adds no criterion
or alternate projection. The four literal readbacks are separate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u v w d

structure actualEPCokerSquareBox31 (D : Type w) [Category.{d} D] where
  topSrc : D
  topDst : D
  botSrc : D
  botDst : D
  top : topSrc ⟶ topDst
  left : topSrc ⟶ botSrc
  right : topDst ⟶ botDst
  bot : botSrc ⟶ botDst
  square : actualArrowSquare31 top left right bot

private def epCokerWhiskerSquareBox31 {C : Type u} {D : Type w} [Category.{v} C] [Category.{d} D]
    (E : C ≌ D) (A B : C) (X Y : D) (f : A ⟶ B) (g : X ⟶ Y)
    (l : X ⟶ E.functor.obj A) (r : Y ⟶ E.functor.obj B)
    (h : actualArrowSquare31 g l r (E.functor.map f)) : actualEPCokerSquareBox31 C where
  topSrc := E.inverse.obj X
  topDst := E.inverse.obj Y
  botSrc := A
  botDst := B
  top := E.inverse.map g
  left := E.inverse.map l ≫ E.unitIso.inv.app A
  right := E.inverse.map r ≫ E.unitIso.inv.app B
  bot := f
  square := actualArrowSquare_whiskerBack31 (A:=A) (B:=B) (X:=X) (Y:=Y) E f g l r h

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epBoxLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epBoxLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)

def EPActualCokerNativeSecondBox31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualEPCokerSquareBox31 (SecondDerived31 R) := by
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
  exact epCokerWhiskerSquareBox31 E AQ BQ AS BS f g l r pre

#print axioms EPActualCokerNativeSecondBox31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
