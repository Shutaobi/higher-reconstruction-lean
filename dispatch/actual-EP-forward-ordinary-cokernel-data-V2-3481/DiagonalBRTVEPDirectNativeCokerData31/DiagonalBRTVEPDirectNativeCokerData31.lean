import HigherReconstruction.DiagonalBRTVEPFaithfulArrowLift31

/-! The same native EP source data, now defined directly by the
ordinary induced cokernel map followed by qAc and qPerf. It is not
defined by applying any inverse comparison to SY. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open DiagonalClasses (pick cls_pick)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev epNativeDirectLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epNativeDirectLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "Θ" => actualSYReferenceSecondFunctor31 k (R:=R)

abbrev epDirectCokerNativeObj31 (X : Table.OriginalHZeroObj31 (ℒ)) : SecondDerived31 R :=
  (typedCoherentSecond31 R).obj (typedLiteralCokerCoherent31 k s X.val)

def epDirectCokerNativeHom31 {X Y : Table.OriginalHZeroObj31 (ℒ)} (f : X ⟶ Y) :
    epDirectCokerNativeObj31 k s X ⟶ epDirectCokerNativeObj31 k s Y :=
  typedLiteralNativeCokerMap31 k s (pick ((ℒ).hom X.val Y.val) 0 f)

def epDirectCokerStudyIso31 (a : Affine F) (X : Table.OriginalHZeroObj31 (ℒ)) :
    (Θ).obj (epDirectCokerNativeObj31 k s X) ≅ (actualSYReferenceLiteralCokerFunctor31 k s a).obj X :=
  (actualSYReferenceSecondFunctor_coherentIso31 k).app (typedLiteralCokerCoherent31 k s X.val)

def epDirectCokerClosedSYMap31 (a : Affine F) {Q T : Z2.Label F}
    (x : (ℒ).ZMap Q T 0) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ ⟶
      (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨T⟩ :=
  (actualSYReferenceLiteralCokerFunctor31 k s a).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem epDirectCokerClosedSYMap_read31 (a : Affine F) {Q T : Z2.Label F}
    (x : (ℒ).ZMap Q T 0) :
    (show (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ ⟶
      (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨T⟩ from typedLiteralSYCokerMap31 k s x) =
      epDirectCokerClosedSYMap31 k s a x := rfl

theorem epDirectCokerRepresentativeSquare31 (a : Affine F) {Q T : Z2.Label F}
    (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (S).model.dg)
      (typedLiteralSYBeforeCokerMap31 k s x)
      (epDirectCokerStudyIso31 k s a ⟨Q⟩).hom
      (epDirectCokerStudyIso31 k s a ⟨T⟩).hom
      (epDirectCokerClosedSYMap31 k s a x) :=
  epActualArrowSquare_right_eq31 (typedLiteralSYCoker_naturality31 k s a x)
    (epDirectCokerClosedSYMap_read31 k s a x)

theorem epDirectCokerNativeHom_square31 (a : Affine F)
    {X Y : Table.OriginalHZeroObj31 (ℒ)} (f : X ⟶ Y) :
    actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (S).model.dg)
      ((Θ).map (epDirectCokerNativeHom31 k s f))
      (epDirectCokerStudyIso31 k s a X).hom (epDirectCokerStudyIso31 k s a Y).hom
      ((actualSYReferenceLiteralCokerFunctor31 k s a).map f) := by
  let x := pick ((ℒ).hom X.val Y.val) 0 f
  have h : (show X ⟶ Y from Table.degreeZero x) = f := cls_pick f
  exact epActualArrowSquare_right_eq31 (epDirectCokerRepresentativeSquare31 k s a x)
    (congrArg ((actualSYReferenceLiteralCokerFunctor31 k s a).map (X:=X) (Y:=Y)) h)

#print axioms epDirectCokerNativeHom31
#print axioms epDirectCokerClosedSYMap_read31
#print axioms epDirectCokerRepresentativeSquare31
#print axioms epDirectCokerNativeHom_square31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
