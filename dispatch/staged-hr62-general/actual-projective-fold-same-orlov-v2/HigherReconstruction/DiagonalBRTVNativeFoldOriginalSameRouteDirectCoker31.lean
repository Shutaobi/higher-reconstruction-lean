import HigherReconstruction.DiagonalBRTVNativeFoldOriginalSameRouteHZero31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawCokerNaturality31

/-! Compare the same actual Orlov inverse on a strict native Fold arrow
with the direct ordinary Fold cokernel map in the old S model. The
two coordinate changes are the previously specified ones, at both ends. -/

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

private abbrev nativeFoldLiteralOldProjectionRail31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  nativeFoldLiteralHZeroFunctor31 A.normalized.potential ⋙ originalLiteralProjectionFunctor31 U nz

private abbrev nativeFoldLiteralOldOrlovRail31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  nativeFoldLiteralHZeroFunctor31 A.normalized.potential ⋙ originalOrlovLiteralInverseH031 U nz

abbrev nativeFoldDirectCokHZeroMark31 (X : ProjectiveStage31 A.normalized.potential) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨foldOriginalDirectCokMark31 U X.base X.projective⟩

def nativeFoldFrameToDirectHZero31 (X : ProjectiveStage31 A.normalized.potential) :
    (nativeFoldLiteralOldProjectionRail31 U nz).obj X ⟶ nativeFoldDirectCokHZeroMark31 U X :=
  foldOriginalCokCoordArrow31 U X.projective

def nativeFoldDirectCokHZeroArrow31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    nativeFoldDirectCokHZeroMark31 U X ⟶ nativeFoldDirectCokHZeroMark31 U Y :=
  foldOriginalDirectCokArrow31 U X.projective Y.projective (show X.base ⟶ Y.base from f)

theorem nativeFoldFrameToDirectHZero_natural31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldLiteralOldProjectionRail31 U nz).map f ≫ nativeFoldFrameToDirectHZero31 U nz Y =
      nativeFoldFrameToDirectHZero31 U nz X ≫ nativeFoldDirectCokHZeroArrow31 U f :=
  foldOriginalDirectCok_natural31 U nz X.projective Y.projective (show X.base ⟶ Y.base from f)

theorem nativeFoldOriginalSameRouteDirect_read31 (N : OriginalOrlovEntryNormalization31 U nz)
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldLiteralOldOrlovRail31 U nz).map f ≫ ((nativeFoldOriginalSameRouteIso31 U nz N).hom.app Y ≫
        nativeFoldFrameToDirectHZero31 U nz Y) =
      ((nativeFoldOriginalSameRouteIso31 U nz N).hom.app X ≫ nativeFoldFrameToDirectHZero31 U nz X) ≫
        nativeFoldDirectCokHZeroArrow31 U f := by
  let j := nativeFoldOriginalSameRouteIso31 U nz N
  let a := nativeFoldFrameToDirectHZero31 U nz X
  let b := nativeFoldFrameToDirectHZero31 U nz Y
  let r := nativeFoldDirectCokHZeroArrow31 U f
  change (nativeFoldLiteralOldOrlovRail31 U nz).map f ≫ (j.hom.app Y ≫ b) = (j.hom.app X ≫ a) ≫ r
  calc
    _ = ((nativeFoldLiteralOldOrlovRail31 U nz).map f ≫ j.hom.app Y) ≫ b := (CategoryTheory.Category.assoc _ _ _).symm
    _ = (j.hom.app X ≫ (nativeFoldLiteralOldProjectionRail31 U nz).map f) ≫ b :=
      congrArg (fun z => z ≫ b) (j.hom.naturality f)
    _ = j.hom.app X ≫ ((nativeFoldLiteralOldProjectionRail31 U nz).map f ≫ b) := CategoryTheory.Category.assoc _ _ _
    _ = j.hom.app X ≫ (a ≫ r) :=
      congrArg (fun z => j.hom.app X ≫ z) (nativeFoldFrameToDirectHZero_natural31 U nz f)
    _ = _ := (CategoryTheory.Category.assoc _ _ _).symm

#print axioms nativeFoldFrameToDirectHZero31
#print axioms nativeFoldFrameToDirectHZero_natural31
#print axioms nativeFoldOriginalSameRouteDirect_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
