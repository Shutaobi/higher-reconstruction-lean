import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The actual point-product coefficients used in the skyscraper
construction: on W take the product over the points of W; restrict
by evaluating the same point. This is on the actual scheme opens,
with no assertion of categorical injectivity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

abbrev NativeActualSchemePointProductSections (I : X → AddCommGrpCat.{u})
    (W : X.Opens) : Type u :=
  ∀ x : {x : X // x ∈ W}, I x.val

def nativeActualSchemePointProductRestrict (I : X → AddCommGrpCat.{u})
    {U V : X.Opens} (h : V ≤ U) :
    NativeActualSchemePointProductSections I U →+ NativeActualSchemePointProductSections I V where
  toFun z x := z ⟨x.val, h x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def nativeActualSchemePointProductPresheaf (I : X → AddCommGrpCat.{u}) :
    X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (NativeActualSchemePointProductSections I V.unop)
  map f := AddCommGrpCat.ofHom (nativeActualSchemePointProductRestrict I (leOfHom f.unop))
  map_id _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    funext x
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    funext x
    rfl

theorem nativeActualSchemePointProductPresheaf_map_apply (I : X → AddCommGrpCat.{u})
    {U V : X.Opensᵒᵖ} (f : U ⟶ V) (z : NativeActualSchemePointProductSections I U.unop)
    (x : {x : X // x ∈ V.unop}) :
    ((nativeActualSchemePointProductPresheaf I).map f z : NativeActualSchemePointProductSections I V.unop) x =
      z ⟨x.val, leOfHom f.unop x.property⟩ := rfl

theorem nativeActualSchemePointProductPresheaf_map_surjective (I : X → AddCommGrpCat.{u})
    {U V : X.Opensᵒᵖ} (f : U ⟶ V) :
    Function.Surjective (fun z : NativeActualSchemePointProductSections I U.unop =>
      ((nativeActualSchemePointProductPresheaf I).map f z : NativeActualSchemePointProductSections I V.unop)) := by
  classical
  intro z
  let b : NativeActualSchemePointProductSections I U.unop :=
    fun x => if hx : x.val ∈ V.unop then z ⟨x.val, hx⟩ else 0
  refine ⟨b, ?_⟩
  funext x
  change (if hx : x.val ∈ V.unop then z ⟨x.val, hx⟩ else 0) = z x
  rw [dif_pos x.property]

#print axioms nativeActualSchemePointProductPresheaf
#print axioms nativeActualSchemePointProductPresheaf_map_apply
#print axioms nativeActualSchemePointProductPresheaf_map_surjective
end HigherReconstruction.D5ActualAffine
end
