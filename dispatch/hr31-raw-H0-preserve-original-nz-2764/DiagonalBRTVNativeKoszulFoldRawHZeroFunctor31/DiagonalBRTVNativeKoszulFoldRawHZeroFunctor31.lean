import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawHZero31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveStage31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Strict termwise-projective K arrows act in the actual original S.H⁰.
The literal matrix representatives still occur in the checked raw arrow,
but there is no inference through a literal MF class-composition instance. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

abbrev nativeFoldRawFrameHZeroMark31 (X : ProjectiveStage31 A.normalized.potential) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨foldOriginalMark31 U X.base X.projective⟩

def nativeFoldRawFrameHZeroArrow31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    nativeFoldRawFrameHZeroMark31 U X ⟶ nativeFoldRawFrameHZeroMark31 U Y :=
  foldOriginalHZero31 U (Q:=X.base) (T:=Y.base) X.projective Y.projective
    (show X.base ⟶ Y.base from f)

include nz

theorem nativeFoldRawFrameHZeroArrow_one31 (X : ProjectiveStage31 A.normalized.potential) :
    nativeFoldRawFrameHZeroArrow31 U (𝟙 X) = 𝟙 (nativeFoldRawFrameHZeroMark31 U X) :=
  foldOriginalHZero_one31 U nz (Q:=X.base) X.projective

theorem nativeFoldRawFrameHZeroArrow_comp31
    {X Y T : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) (g : Y ⟶ T) :
    nativeFoldRawFrameHZeroArrow31 U (f ≫ g) =
      nativeFoldRawFrameHZeroArrow31 U f ≫ nativeFoldRawFrameHZeroArrow31 U g :=
  foldOriginalHZero_comp31 U nz (Q:=X.base) (T:=Y.base) (V:=T.base)
    X.projective Y.projective T.projective (show X.base ⟶ Y.base from f) (show Y.base ⟶ T.base from g)

def nativeFoldRawFrameHZeroFunctor31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg where
  obj X := nativeFoldRawFrameHZeroMark31 U X
  map {X Y} f := nativeFoldRawFrameHZeroArrow31 U (X:=X) (Y:=Y) f
  map_id X := nativeFoldRawFrameHZeroArrow_one31 U nz X
  map_comp {X Y T} f g := nativeFoldRawFrameHZeroArrow_comp31 U nz (X:=X) (Y:=Y) (T:=T) f g

theorem nativeFoldRawFrameHZeroFunctor_read31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldRawFrameHZeroFunctor31 U nz).map f =
      foldOriginalHZero31 U (Q:=X.base) (T:=Y.base) X.projective Y.projective
        (show X.base ⟶ Y.base from f) := rfl

#print axioms nativeFoldRawFrameHZeroArrow_one31
#print axioms nativeFoldRawFrameHZeroArrow_comp31
#print axioms nativeFoldRawFrameHZeroFunctor31
#print axioms nativeFoldRawFrameHZeroFunctor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
