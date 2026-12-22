import D5ActualMeetEndGenuineRestrictLaws
import D5ActualMeetEndRestrictAddHom
import D5ActualMeetEndOpenModule
import D5ActualMeetEndOpenScalarHereditary

/-! The actual End-module presheaf before sheaf descent. Its value at
W is the endomorphisms of C_W(T), with the checked genuine restriction
and the actual O(W)-action, for the same original T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetEndAddPresheaf (T : X.Modules) :
    X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (End (nativeActualMeetCoefficientSheaf V.unop T))
  map f := AddCommGrpCat.ofHom
    (nativeActualMeetEndRestrictAddHom _ _ (leOfHom f.unop) T)
  map_id V := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro g
    exact nativeActualMeetEndRestrict_self V.unop T g
  map_comp {U V W} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    exact (nativeActualMeetEndRestrict_comp U.unop V.unop W.unop
      (leOfHom f.unop) (leOfHom g.unop) T z).symm

theorem nativeActualMeetEndRestrictAddHom_smul (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (a : chartRing W) (g : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrictAddHom W V h T
      (@SMul.smul (X.presheaf.obj (op W)) (End (nativeActualMeetCoefficientSheaf W T))
        (nativeActualMeetEndOpenModule W T).toSMul a g) =
      @SMul.smul (X.presheaf.obj (op V)) (End (nativeActualMeetCoefficientSheaf V T))
        (nativeActualMeetEndOpenModule V T).toSMul (nativeActualOpenRingRestriction W V h a)
        (nativeActualMeetEndRestrictAddHom W V h T g) :=
  nativeActualMeetEndRestrict_openScalar_mul W V h T a g

def nativeActualMeetEndModulePresheaf (T : X.Modules) :
    PresheafOfModules X.ringCatSheaf.val := by
  let F := nativeActualMeetEndAddPresheaf T
  letI (V : X.Opensᵒᵖ) : Module (X.ringCatSheaf.val.obj V) (F.obj V) :=
    show Module (X.presheaf.obj V) (End (nativeActualMeetCoefficientSheaf V.unop T)) from
      nativeActualMeetEndOpenModule V.unop T
  have hlin ⦃U V : X.Opensᵒᵖ⦄ (f : U ⟶ V) (a : X.ringCatSheaf.val.obj U) (g : F.obj U) :
      F.map f (a • g) = (X.ringCatSheaf.val.map f).hom a • F.map f g := by
    let h : V.unop ≤ U.unop := leOfHom f.unop
    let p : U ⟶ V := (homOfLE h).op
    let b : chartRing U.unop := a
    let z : End (nativeActualMeetCoefficientSheaf U.unop T) := g
    let r := nativeActualMeetEndRestrictAddHom U.unop V.unop h T
    have same : p = f := Subsingleton.elim _ _
    have read : nativeActualOpenRingRestriction U.unop V.unop h b =
        (X.ringCatSheaf.val.map f).hom a := by
      change (X.ringCatSheaf.val.map p).hom b = (X.ringCatSheaf.val.map f).hom a
      rw [same]
    let smulU (c : chartRing U.unop) (x : End (nativeActualMeetCoefficientSheaf U.unop T)) :=
      @SMul.smul (X.presheaf.obj (op U.unop)) (End (nativeActualMeetCoefficientSheaf U.unop T))
        (nativeActualMeetEndOpenModule U.unop T).toSMul c x
    let smulV (c : chartRing V.unop) (x : End (nativeActualMeetCoefficientSheaf V.unop T)) :=
      @SMul.smul (X.presheaf.obj (op V.unop)) (End (nativeActualMeetCoefficientSheaf V.unop T))
        (nativeActualMeetEndOpenModule V.unop T).toSMul c x
    change r (smulU b z) = smulV ((X.ringCatSheaf.val.map f).hom a) (r z)
    calc
      _ = smulV (nativeActualOpenRingRestriction U.unop V.unop h b) (r z) :=
        nativeActualMeetEndRestrictAddHom_smul U.unop V.unop h T b z
      _ = _ := congrArg (fun c : chartRing V.unop => smulV c (r z)) read
  exact PresheafOfModules.ofPresheaf F hlin

theorem nativeActualMeetEndModulePresheaf_underlying (T : X.Modules) :
    (nativeActualMeetEndModulePresheaf T).presheaf = nativeActualMeetEndAddPresheaf T := rfl

theorem nativeActualMeetEndModulePresheaf_restrict (T : X.Modules)
    {W V : X.Opens} (h : V ≤ W) (g : End (nativeActualMeetCoefficientSheaf W T)) :
    ((nativeActualMeetEndModulePresheaf T).presheaf.map (homOfLE h).op g :
      End (nativeActualMeetCoefficientSheaf V T)) = nativeActualMeetEndRestrict W V h T g := rfl

#print axioms nativeActualMeetEndAddPresheaf
#print axioms nativeActualMeetEndRestrictAddHom_smul
#print axioms nativeActualMeetEndModulePresheaf
#print axioms nativeActualMeetEndModulePresheaf_underlying
#print axioms nativeActualMeetEndModulePresheaf_restrict
end HigherReconstruction.D5ActualAffine
end
