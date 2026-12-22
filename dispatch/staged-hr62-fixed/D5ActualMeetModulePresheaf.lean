import D5ActualModuleDirectImage
import D5ActualAtlasSectionsRestriction

/-! At an open V of the original X, the coefficient for W has
the original sections over V ∩ W. Its module action is restriction
of scalars along Γ(V,O) → Γ(V ∩ W,O), not a new choice of ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetOpenFunctor (W : X.Opens) : X.Opens ⥤ X.Opens where
  obj V := V ⊓ W
  map f := homOfLE (inf_le_inf_right W (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

abbrev nativeActualMeetSections (W : X.Opens) (T : X.Modules) :
    X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (nativeActualMeetOpenFunctor W).op ⋙ T.val.presheaf

def nativeActualMeetModulePresheaf (W : X.Opens) (T : X.Modules) :
    PresheafOfModules X.ringCatSheaf.val := by
  let G := (nativeActualMeetOpenFunctor W).op
  let F := nativeActualMeetSections W T
  let j (V : X.Opensᵒᵖ) : V ⟶ G.obj V :=
    (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op
  letI (V : X.Opensᵒᵖ) : Module (X.ringCatSheaf.val.obj V) (F.obj V) :=
    show Module (chartRing V.unop) (chartSections (V.unop ⊓ W) T) from
      nativeActualSectionModule V.unop (V.unop ⊓ W) inf_le_left T
  have hlin ⦃U V : X.Opensᵒᵖ⦄ (f : U ⟶ V) (r : X.ringCatSheaf.val.obj U) (x : F.obj U) :
      F.map f (r • x) = (X.ringCatSheaf.val.map f).hom r • F.map f x := by
    have square : f ≫ j V = j U ≫ G.map f := Subsingleton.elim _ _
    have squareRing : X.ringCatSheaf.val.map f ≫ X.ringCatSheaf.val.map (j V) =
        X.ringCatSheaf.val.map (j U) ≫ X.ringCatSheaf.val.map (G.map f) := by
      rw [← X.ringCatSheaf.val.map_comp, ← X.ringCatSheaf.val.map_comp, square]
    have h : (X.ringCatSheaf.val.map (j V)).hom ((X.ringCatSheaf.val.map f).hom r) =
        (X.ringCatSheaf.val.map (G.map f)).hom ((X.ringCatSheaf.val.map (j U)).hom r) :=
      DFunLike.congr_fun (congrArg (fun k => k.hom) squareRing) r
    let z : chartSections (U.unop ⊓ W) T := x
    change T.val.map (G.map f) (((X.ringCatSheaf.val.map (j U)).hom r) • z) =
      (X.ringCatSheaf.val.map (j V)).hom ((X.ringCatSheaf.val.map f).hom r) • T.val.map (G.map f) z
    rw [h]
    exact T.val.map_smul (G.map f) ((X.ringCatSheaf.val.map (j U)).hom r) z
  exact PresheafOfModules.ofPresheaf F hlin

theorem nativeActualMeetModulePresheaf_sections (W : X.Opens) (T : X.Modules) :
    (nativeActualMeetModulePresheaf W T).presheaf = nativeActualMeetSections W T :=
  rfl

#print axioms nativeActualMeetOpenFunctor
#print axioms nativeActualMeetModulePresheaf
#print axioms nativeActualMeetModulePresheaf_sections
end HigherReconstruction.D5ActualAffine
end
