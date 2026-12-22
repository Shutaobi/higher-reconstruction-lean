import HigherReconstruction.DiagonalBRTVEPFaithfulArrowLift31

/-! A chosen representative model reads a known H⁰ functor on an
ordinary source. Construct the native quotient functor abstractly
from that readback and the canonical projection natural isomorphism.
Only this generic file forms the dependent composition equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
universe a c d u v w z j

structure epCoherentRepresentativeData31 {A : Type u} {C : Type v} {T : Type w}
    [Category.{a} A] [Category.{c} C] [Category.{d} T]
    (G : A ⥤ T) (K : C ⥤ T) where
  coh : C → A
  reps : C → C → Type z
  cls : ∀ {X Y}, reps X Y → (X ⟶ Y)
  choose : ∀ {X Y}, (X ⟶ Y) → reps X Y
  cls_choose : ∀ {X Y} (f : X ⟶ Y), cls (choose f) = f
  ordinary : ∀ {X Y}, reps X Y → (coh X ⟶ coh Y)
  objEq : ∀ X, G.obj (coh X) = K.obj X
  arrowEq : ∀ {X Y} (x : reps X Y), HEq (G.map (ordinary x)) (K.map (cls x))

private theorem epSquare_eqToHom_read31 {T : Type w} [Category.{d} T]
    {A B C D : T} (eA : A=C) (eB : B=D) {f : A ⟶ B} {g : C ⟶ D}
    (h : HEq f g) : actualArrowSquare31 f (eqToHom eA) (eqToHom eB) g := by
  subst C
  subst D
  have e := eq_of_heq h
  subst g
  show f ≫ eqToHom rfl = eqToHom rfl ≫ f
  simp

section Model
variable {A : Type u} {C : Type v} {T : Type w} {D : Type j}
  [Category.{a} A] [Category.{c} C] [Category.{d} T] [Category D]
variable {G : A ⥤ T} {K : C ⥤ T}
variable (data : epCoherentRepresentativeData31 G K)
variable (P : A ⥤ D) (H : D ⥤ T) (J : P ⋙ H ≅ G)

def epCoherentLiftObj31 (X : C) : D := P.obj (data.coh X)

def epCoherentLiftMap31 {X Y : C} (f : X ⟶ Y) :
    epCoherentLiftObj31 data P X ⟶ epCoherentLiftObj31 data P Y :=
  P.map (data.ordinary (data.choose f))

def epCoherentLiftTag31 (X : C) : H.obj (epCoherentLiftObj31 data P X) ≅ K.obj X :=
  J.app (data.coh X) ≪≫ eqToIso (data.objEq X)

theorem epCoherentRepresentative_square31 {X Y : C} (x : data.reps X Y) :
    actualArrowSquare31 (H.map (P.map (data.ordinary x)))
      (epCoherentLiftTag31 data P H J X).hom (epCoherentLiftTag31 data P H J Y).hom (K.map (data.cls x)) :=
  actualArrowSquare_join31
    (actualArrowSquare_naturality31 J (data.ordinary x) rfl)
    (epSquare_eqToHom_read31 (data.objEq X) (data.objEq Y) (data.arrowEq x))

theorem epCoherentLiftMap_square31 {X Y : C} (f : X ⟶ Y) :
    actualArrowSquare31 (H.map (epCoherentLiftMap31 data P f))
      (epCoherentLiftTag31 data P H J X).hom (epCoherentLiftTag31 data P H J Y).hom (K.map f) :=
  epActualArrowSquare_right_eq31 (epCoherentRepresentative_square31 data P H J (data.choose f))
    (congrArg (K.map (X:=X) (Y:=Y)) (data.cls_choose f))

variable [H.Faithful]

def epCoherentRepresentativeLift31 : C ⥤ D :=
  epFaithfulArrowLift31 H K (epCoherentLiftObj31 data P) (fun f => epCoherentLiftMap31 data P f)
    (epCoherentLiftTag31 data P H J) (fun f => epCoherentLiftMap_square31 data P H J f)

def epCoherentRepresentativeLift_iso31 : epCoherentRepresentativeLift31 data P H J ⋙ H ≅ K :=
  epFaithfulArrowLift_iso31 H K (epCoherentLiftObj31 data P) (fun f => epCoherentLiftMap31 data P f)
    (epCoherentLiftTag31 data P H J) (fun f => epCoherentLiftMap_square31 data P H J f)

theorem epCoherentRepresentativeLift_read31 {X Y : C} (f : X ⟶ Y)
    (x : data.reps X Y) (hx : data.cls x = f) :
    (epCoherentRepresentativeLift31 data P H J).map f = P.map (data.ordinary x) :=
  epFaithfulArrowLift_readSame31 H K (epCoherentLiftObj31 data P) (fun f => epCoherentLiftMap31 data P f)
    (epCoherentLiftTag31 data P H J) (fun f => epCoherentLiftMap_square31 data P H J f)
    f (P.map (data.ordinary x))
    (epActualArrowSquare_right_eq31 (epCoherentRepresentative_square31 data P H J x)
      (congrArg (K.map (X:=X) (Y:=Y)) hx))

end Model

#print axioms epCoherentRepresentative_square31
#print axioms epCoherentRepresentativeLift31
#print axioms epCoherentRepresentativeLift_iso31
#print axioms epCoherentRepresentativeLift_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
