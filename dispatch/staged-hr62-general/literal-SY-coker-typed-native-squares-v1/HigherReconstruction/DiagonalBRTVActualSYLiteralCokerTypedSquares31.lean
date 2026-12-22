import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! The ordinary matrix-to-cokernel arrow in the actual canonical
quotient, at the two genuinely marked labels. The categorical
equations are formed once over abstract small Hom types; this avoids
elaborating compositions in two reducibly different, large models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh StalkBounded
universe u v w d

/-- An actual equality of compositions, not a replacement comparison. -/
def actualArrowSquare31 {D : Type w} [Category.{d} D]
    {A B A' B' : D} (f : A ⟶ B) (l : A ⟶ A') (r : B ⟶ B') (g : A' ⟶ B') : Prop :=
  f ≫ r = l ≫ g

theorem actualArrowSquare_naturality31 {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{d} D] {P Q : C ⥤ D} (j : P ≅ Q) {A B : C}
    (f : A ⟶ B) {g : Q.obj A ⟶ Q.obj B} (h : g = Q.map f) :
    actualArrowSquare31 (P.map f) (j.hom.app A) (j.hom.app B) g := by
  subst g
  exact j.hom.naturality f

theorem actualArrowSquare_invNaturality31 {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{d} D] {P Q : C ⥤ D} (j : P ≅ Q) {A B : C}
    (f : A ⟶ B) {g : Q.obj A ⟶ Q.obj B} (h : g = Q.map f) :
    actualArrowSquare31 g (j.inv.app A) (j.inv.app B) (P.map f) := by
  subst g
  exact j.inv.naturality f

theorem actualArrowSquare_whiskerBack31 {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{d} D] (E : C ≌ D)
    {A B : C} {X Y : D} (f : A ⟶ B) (g : X ⟶ Y)
    (l : X ⟶ E.functor.obj A) (r : Y ⟶ E.functor.obj B)
    (h : actualArrowSquare31 g l r (E.functor.map f)) :
    actualArrowSquare31 (E.inverse.map g)
      (E.inverse.map l ≫ E.unitIso.inv.app A)
      (E.inverse.map r ≫ E.unitIso.inv.app B) f := by
  change g ≫ r = l ≫ E.functor.map f at h
  show E.inverse.map g ≫ (E.inverse.map r ≫ E.unitIso.inv.app B) =
    (E.inverse.map l ≫ E.unitIso.inv.app A) ≫ f
  let uA := E.unitIso.inv.app A
  let uB := E.unitIso.inv.app B
  calc
    _ = (E.inverse.map g ≫ E.inverse.map r) ≫ uB := (Category.assoc _ _ _).symm
    _ = (E.inverse.map l ≫ E.inverse.map (E.functor.map f)) ≫ uB := by
      rw [← E.inverse.map_comp, h, E.inverse.map_comp]
    _ = E.inverse.map l ≫ (E.inverse.map (E.functor.map f) ≫ uB) := Category.assoc _ _ _
    _ = E.inverse.map l ≫ (uA ≫ f) :=
      congrArg (fun z => E.inverse.map l ≫ z) (E.unitIso.inv.naturality f)
    _ = _ := (Category.assoc _ _ _).symm

theorem actualArrowSquare_join31 {D : Type w} [Category.{d} D]
    {X X' Y Y' Z Z' : D} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {uX : X ⟶ Y} {uX' : X' ⟶ Y'} {vY : Y ⟶ Z} {vY' : Y' ⟶ Z'}
    (h₀ : actualArrowSquare31 f uX uX' g) (h₁ : actualArrowSquare31 g vY vY' h) :
    actualArrowSquare31 f (uX ≫ vY) (uX' ≫ vY') h := by
  change f ≫ uX' = uX ≫ g at h₀
  change g ≫ vY' = vY ≫ h at h₁
  show f ≫ (uX' ≫ vY') = (uX ≫ vY) ≫ h
  calc
    _ = (f ≫ uX') ≫ vY' := (Category.assoc _ _ _).symm
    _ = (uX ≫ g) ≫ vY' := congrArg (fun z => z ≫ vY') h₀
    _ = uX ≫ (g ≫ vY') := Category.assoc _ _ _
    _ = uX ≫ (vY ≫ h) := congrArg (fun z => uX ≫ z) h₁
    _ = _ := (Category.assoc _ _ _).symm

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4300

private abbrev typedLiteralCokerTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => typedLiteralCokerTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)

abbrev typedLiteralCokerCoherent31 (Q : Z2.Label F) : OriginalCohCat31 R :=
  ⟨s.entryCok Q.down⟩

def typedLiteralCoherentCokerMap31 (x : (ℒ).ZMap Q T 0) :
    typedLiteralCokerCoherent31 k s Q ⟶ typedLiteralCokerCoherent31 k s T :=
  s.onLiteralClosedCoker31 x

abbrev typedCoherentSecond31 (R : Type u) [CommRing R] :
    OriginalCohCat31 R ⥤ SecondDerived31 R :=
  OriginalCohCat31.stalkFunctor31 R ⋙ (qAc R ⋙ qPerf31 R)

def typedLiteralNativeCokerMap31 (x : (ℒ).ZMap Q T 0) :
    (typedCoherentSecond31 R).obj (typedLiteralCokerCoherent31 k s Q) ⟶
      (typedCoherentSecond31 R).obj (typedLiteralCokerCoherent31 k s T) :=
  (typedCoherentSecond31 R).map (typedLiteralCoherentCokerMap31 k s x)

def typedLiteralSYCokerMap31 (x : (ℒ).ZMap Q T 0) :
    (actualSYCoherentProjectionFunctor31 k).obj (typedLiteralCokerCoherent31 k s Q) ⟶
      (actualSYCoherentProjectionFunctor31 k).obj (typedLiteralCokerCoherent31 k s T) :=
  actualSYReferenceLiteralCokerHom31 k s (Table.degreeZero x)

theorem typedLiteralSYCokerMap_read31 (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    typedLiteralSYCokerMap31 k s x =
      (actualSYCoherentProjectionFunctor31 k).map (typedLiteralCoherentCokerMap31 k s x) :=
  actualSYReferenceLiteralCokerHom_cls31 k s a x

def typedLiteralSYBeforeCokerMap31 (x : (ℒ).ZMap Q T 0) :
    (typedCoherentSecond31 R ⋙ actualSYReferenceSecondFunctor31 k).obj
        (typedLiteralCokerCoherent31 k s Q) ⟶
      (typedCoherentSecond31 R ⋙ actualSYReferenceSecondFunctor31 k).obj
        (typedLiteralCokerCoherent31 k s T) :=
  (actualSYReferenceSecondFunctor31 k).map (typedLiteralNativeCokerMap31 k s x)

theorem typedLiteralSYCoker_naturality31 (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (S).model.dg)
      (typedLiteralSYBeforeCokerMap31 k s x)
      ((actualSYReferenceSecondFunctor_coherentIso31 k).hom.app (typedLiteralCokerCoherent31 k s Q))
      ((actualSYReferenceSecondFunctor_coherentIso31 k).hom.app (typedLiteralCokerCoherent31 k s T))
      (typedLiteralSYCokerMap31 k s x) :=
  actualArrowSquare_naturality31 (actualSYReferenceSecondFunctor_coherentIso31 k)
    (typedLiteralCoherentCokerMap31 k s x) (typedLiteralSYCokerMap_read31 k s a x)

theorem typedLiteralSYCoker_invNaturality31 (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (S).model.dg)
      (typedLiteralSYCokerMap31 k s x)
      ((actualSYReferenceSecondFunctor_coherentIso31 k).inv.app (typedLiteralCokerCoherent31 k s Q))
      ((actualSYReferenceSecondFunctor_coherentIso31 k).inv.app (typedLiteralCokerCoherent31 k s T))
      (typedLiteralSYBeforeCokerMap31 k s x) :=
  actualArrowSquare_invNaturality31 (actualSYReferenceSecondFunctor_coherentIso31 k)
    (typedLiteralCoherentCokerMap31 k s x) (typedLiteralSYCokerMap_read31 k s a x)

#print axioms actualArrowSquare_whiskerBack31
#print axioms actualArrowSquare_join31
#print axioms typedLiteralSYCokerMap_read31
#print axioms typedLiteralSYCoker_naturality31
#print axioms typedLiteralSYCoker_invNaturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
