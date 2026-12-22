import Mathlib.CategoryTheory.Localization.Construction

/-! The ordinary category that formally inverts exactly one specified
typed arrow. Any actual recipient that inverts that same arrow reads
both the positive arrow and its formal inverse without changing marks. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory
universe u v a b
variable {C : Type u} [Category.{v} C]

inductive OneExactDenominator31 {A B : C} (α : A ⟶ B) :
    ∀ {X Y : C}, (X ⟶ Y) → Prop
  | exactArrow : OneExactDenominator31 α α

def oneExactDenominators31 {A B : C} (α : A ⟶ B) : MorphismProperty C :=
  fun _ _ f => OneExactDenominator31 α f

variable {A B : C} (α : A ⟶ B)

abbrev OneExactLocalization31 := (oneExactDenominators31 α).Localization

abbrev oneExactQ31 : C ⥤ OneExactLocalization31 α :=
  (oneExactDenominators31 α).Q

def oneExactIso31 : (oneExactQ31 α).obj A ≅ (oneExactQ31 α).obj B :=
  Localization.Construction.wIso α (OneExactDenominator31.exactArrow (α:=α))

variable {D : Type a} [Category.{b} D] (G : C ⥤ D)

theorem oneExactInverts31 (h : IsIso (G.map α)) :
    (oneExactDenominators31 α).IsInvertedBy G := by
  intro X Y f hf
  change OneExactDenominator31 α f at hf
  cases hf
  exact h

def oneExactLift31 (h : IsIso (G.map α)) : OneExactLocalization31 α ⥤ D :=
  Localization.Construction.lift G (oneExactInverts31 α G h)

theorem oneExactLift_map31 (h : IsIso (G.map α)) {X Y : C} (f : X ⟶ Y) :
    (oneExactLift31 α G h).map ((oneExactQ31 α).map f) = G.map f :=
  eq_of_heq (Functor.hcongr_hom (Localization.Construction.fac G (oneExactInverts31 α G h)) f)

theorem oneExactLift_inv31 (h : IsIso (G.map α)) (i : G.obj A ≅ G.obj B)
    (hi : i.hom = G.map α) :
    (oneExactLift31 α G h).map (oneExactIso31 α).inv = i.inv := by
  let j : G.obj A ≅ G.obj B := (oneExactLift31 α G h).mapIso (oneExactIso31 α)
  have e : j.hom = i.hom := (oneExactLift_map31 α G h α).trans hi.symm
  exact congrArg Iso.inv (Iso.ext e)

#print axioms oneExactIso31
#print axioms oneExactLift_map31
#print axioms oneExactLift_inv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
