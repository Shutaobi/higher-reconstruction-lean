import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawHZeroFunctor31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawCokerNaturality31

/-! The direct unframed Fold cokernel in the same original S.H⁰.
The natural square is the verified one for actual Fold f; conjugation
uses the genuine coordinate maps and does not choose an Orlov route. -/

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

private def functorOfCoordinateMaps31 {C : Type*} {D : Type*}
    [Category C] [Category D] (H : C ⥤ D) (obj : C → D)
    (a : ∀ X, H.obj X ≅ obj X)
    (φ : ∀ {X Y}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (comm : ∀ {X Y} (f : X ⟶ Y), H.map f ≫ (a Y).hom = (a X).hom ≫ φ f) :
    C ⥤ D where
  obj := obj
  map {X Y} f := φ (X:=X) (Y:=Y) f
  map_id X := by
    apply (cancel_epi (a X).hom).mp
    calc
      _ = H.map (𝟙 X) ≫ (a X).hom := (comm (𝟙 X)).symm
      _ = (a X).hom := by rw [H.map_id, CategoryTheory.Category.id_comp]
      _ = _ := (CategoryTheory.Category.comp_id _).symm
  map_comp {X Y T} f g := by
    apply (cancel_epi (a X).hom).mp
    calc
      _ = H.map (f ≫ g) ≫ (a T).hom := (comm (f ≫ g)).symm
      _ = (H.map f ≫ H.map g) ≫ (a T).hom :=
        congrArg (fun z : H.obj X ⟶ H.obj T => z ≫ (a T).hom) (H.map_comp f g)
      _ = H.map f ≫ (H.map g ≫ (a T).hom) := CategoryTheory.Category.assoc _ _ _
      _ = H.map f ≫ ((a Y).hom ≫ φ g) := congrArg (fun z => H.map f ≫ z) (comm g)
      _ = (H.map f ≫ (a Y).hom) ≫ φ g := (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((a X).hom ≫ φ f) ≫ φ g := congrArg (fun z => z ≫ φ g) (comm f)
      _ = _ := CategoryTheory.Category.assoc _ _ _

abbrev nativeFoldDirectCokHZeroMark31 (X : ProjectiveStage31 A.normalized.potential) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨foldOriginalDirectCokMark31 U X.base X.projective⟩

def nativeFoldFrameToDirectHZero31 (X : ProjectiveStage31 A.normalized.potential) :
    nativeFoldRawFrameHZeroMark31 U X ⟶ nativeFoldDirectCokHZeroMark31 U X :=
  foldOriginalCokCoordArrow31 U (Q:=X.base) X.projective

def nativeFoldDirectCokHZeroArrow31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    nativeFoldDirectCokHZeroMark31 U X ⟶ nativeFoldDirectCokHZeroMark31 U Y :=
  foldOriginalDirectCokArrow31 U (Q:=X.base) (T:=Y.base) X.projective Y.projective
    (show X.base ⟶ Y.base from f)

theorem nativeFoldFrameToDirectHZero_isIso31 (X : ProjectiveStage31 A.normalized.potential) :
    IsIso (nativeFoldFrameToDirectHZero31 U X) :=
  (Table.originalHZero_isIso_iff31 U.singular.model.dg
    (foldOriginalCokCoordArrow31 U (Q:=X.base) X.projective)).mpr
      (foldOriginalCokCoordArrow_invertible31 U (Q:=X.base) X.projective)

def nativeFoldFrameToDirectComponent31 (X : ProjectiveStage31 A.normalized.potential) :
    (nativeFoldRawFrameHZeroFunctor31 U nz).obj X ≅ nativeFoldDirectCokHZeroMark31 U X :=
  letI := nativeFoldFrameToDirectHZero_isIso31 U X
  asIso (nativeFoldFrameToDirectHZero31 U X)

theorem nativeFoldFrameToDirectHZero_natural31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldRawFrameHZeroFunctor31 U nz).map f ≫ nativeFoldFrameToDirectHZero31 U Y =
      nativeFoldFrameToDirectHZero31 U X ≫ nativeFoldDirectCokHZeroArrow31 U f :=
  foldOriginalDirectCok_natural31 U nz (Q:=X.base) (T:=Y.base)
    X.projective Y.projective (show X.base ⟶ Y.base from f)

def nativeFoldDirectCokHZeroFunctor31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  functorOfCoordinateMaps31 (nativeFoldRawFrameHZeroFunctor31 U nz)
    (nativeFoldDirectCokHZeroMark31 U) (nativeFoldFrameToDirectComponent31 U nz)
    (fun {_ _} f => nativeFoldDirectCokHZeroArrow31 U f)
    (fun {_ _} f => nativeFoldFrameToDirectHZero_natural31 U nz f)

theorem nativeFoldDirectCokHZeroFunctor_read31
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldDirectCokHZeroFunctor31 U nz).map f = nativeFoldDirectCokHZeroArrow31 U f := rfl

def nativeFoldRawFrameToDirectIso31 :
    nativeFoldRawFrameHZeroFunctor31 U nz ≅ nativeFoldDirectCokHZeroFunctor31 U nz :=
  NatIso.ofComponents (nativeFoldFrameToDirectComponent31 U nz)
    (fun {_ _} f => nativeFoldFrameToDirectHZero_natural31 U nz f)

#print axioms nativeFoldFrameToDirectHZero_isIso31
#print axioms nativeFoldFrameToDirectHZero_natural31
#print axioms nativeFoldDirectCokHZeroFunctor31
#print axioms nativeFoldDirectCokHZeroFunctor_read31
#print axioms nativeFoldRawFrameToDirectIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
