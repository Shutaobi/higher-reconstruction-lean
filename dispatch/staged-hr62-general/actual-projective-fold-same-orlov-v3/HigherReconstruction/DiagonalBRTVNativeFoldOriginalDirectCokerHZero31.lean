import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralHZeroFunctor31
import HigherReconstruction.DiagonalBRTVOriginalLiteralProjectionFunctor31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawCokerNaturality31

/-! The genuine strict native Fold arrow goes to its own direct
ordinary cokernel on the original S model. The categorical laws are
transported through the same coordinate isomorphism, before and
independently of the chosen Orlov normalization. -/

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

abbrev nativeFoldLiteralProjectionRail31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  nativeFoldLiteralHZeroFunctor31 A.normalized.potential ⋙ originalLiteralProjectionFunctor31 U nz

abbrev nativeFoldDirectCokHZeroMark31 (X : ProjectiveStage31 A.normalized.potential) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨foldOriginalDirectCokMark31 U X.base X.projective⟩

def nativeFoldFrameToDirectHZero31 (X : ProjectiveStage31 A.normalized.potential) :
    (nativeFoldLiteralProjectionRail31 U nz).obj X ⟶ nativeFoldDirectCokHZeroMark31 U X :=
  foldOriginalCokCoordArrow31 U X.projective

def nativeFoldDirectCokHZeroArrow31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    nativeFoldDirectCokHZeroMark31 U X ⟶ nativeFoldDirectCokHZeroMark31 U Y :=
  foldOriginalDirectCokArrow31 U X.projective Y.projective (show X.base ⟶ Y.base from f)

theorem nativeFoldFrameToDirectHZero_isIso31 (X : ProjectiveStage31 A.normalized.potential) :
    IsIso (nativeFoldFrameToDirectHZero31 U nz X) :=
  (Table.originalHZero_isIso_iff31 U.singular.model.dg
    (foldOriginalCokCoordArrow31 U X.projective)).mpr
      (foldOriginalCokCoordArrow_invertible31 U X.projective)

theorem nativeFoldFrameToDirectHZero_natural31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldLiteralProjectionRail31 U nz).map f ≫ nativeFoldFrameToDirectHZero31 U nz Y =
      nativeFoldFrameToDirectHZero31 U nz X ≫ nativeFoldDirectCokHZeroArrow31 U f :=
  foldOriginalDirectCok_natural31 U nz X.projective Y.projective (show X.base ⟶ Y.base from f)

theorem nativeFoldDirectCokHZero_one31 (X : ProjectiveStage31 A.normalized.potential) :
    nativeFoldDirectCokHZeroArrow31 U (𝟙 X) = 𝟙 (nativeFoldDirectCokHZeroMark31 U X) := by
  let H := nativeFoldLiteralProjectionRail31 U nz
  let j := nativeFoldFrameToDirectHZero31 U nz X
  letI : IsIso j := nativeFoldFrameToDirectHZero_isIso31 U nz X
  apply (cancel_epi j).mp
  calc
    _ = H.map (𝟙 X) ≫ j := (nativeFoldFrameToDirectHZero_natural31 U nz (𝟙 X)).symm
    _ = j := by rw [H.map_id,CategoryTheory.Category.id_comp]
    _ = _ := (CategoryTheory.Category.comp_id _).symm

theorem nativeFoldDirectCokHZero_comp31
    {X Y T : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) (g : Y ⟶ T) :
    nativeFoldDirectCokHZeroArrow31 U (f ≫ g) =
      nativeFoldDirectCokHZeroArrow31 U f ≫ nativeFoldDirectCokHZeroArrow31 U g := by
  let H := nativeFoldLiteralProjectionRail31 U nz
  let i := nativeFoldFrameToDirectHZero31 U nz X
  let j := nativeFoldFrameToDirectHZero31 U nz Y
  let t := nativeFoldFrameToDirectHZero31 U nz T
  letI : IsIso i := nativeFoldFrameToDirectHZero_isIso31 U nz X
  apply (cancel_epi i).mp
  calc
    _ = H.map (f ≫ g) ≫ t := (nativeFoldFrameToDirectHZero_natural31 U nz (f ≫ g)).symm
    _ = (H.map f ≫ H.map g) ≫ t :=
      congrArg (fun a : H.obj X ⟶ H.obj T => a ≫ t) (H.map_comp f g)
    _ = H.map f ≫ (H.map g ≫ t) := CategoryTheory.Category.assoc _ _ _
    _ = H.map f ≫ (j ≫ nativeFoldDirectCokHZeroArrow31 U g) :=
      congrArg (fun a => H.map f ≫ a) (nativeFoldFrameToDirectHZero_natural31 U nz g)
    _ = (H.map f ≫ j) ≫ nativeFoldDirectCokHZeroArrow31 U g :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = (i ≫ nativeFoldDirectCokHZeroArrow31 U f) ≫ nativeFoldDirectCokHZeroArrow31 U g :=
      congrArg (fun a => a ≫ nativeFoldDirectCokHZeroArrow31 U g)
        (nativeFoldFrameToDirectHZero_natural31 U nz f)
    _ = _ := CategoryTheory.Category.assoc _ _ _

def nativeFoldDirectCokHZeroFunctor31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg where
  obj X := nativeFoldDirectCokHZeroMark31 U X
  map f := nativeFoldDirectCokHZeroArrow31 U f
  map_id X := nativeFoldDirectCokHZero_one31 U nz X
  map_comp f g := nativeFoldDirectCokHZero_comp31 U nz f g

def nativeFoldLiteralToDirectIso31 :
    nativeFoldLiteralProjectionRail31 U nz ≅ nativeFoldDirectCokHZeroFunctor31 U nz :=
  NatIso.ofComponents (fun X =>
    letI := nativeFoldFrameToDirectHZero_isIso31 U nz X
    asIso (nativeFoldFrameToDirectHZero31 U nz X))
    (fun {_ _} f => nativeFoldFrameToDirectHZero_natural31 U nz f)

#print axioms nativeFoldFrameToDirectHZero_isIso31
#print axioms nativeFoldFrameToDirectHZero_natural31
#print axioms nativeFoldDirectCokHZero_one31
#print axioms nativeFoldDirectCokHZero_comp31
#print axioms nativeFoldDirectCokHZeroFunctor31
#print axioms nativeFoldLiteralToDirectIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
