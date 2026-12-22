import D5ActualGlobalEndAlgebraScalar

/-! The actual global sections of the specified sheaf, with scalars
restricted from the given affine contraction. Evaluating a morphism
at the genuine top open then gives its actual global linear map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

abbrev NativeActualGlobalSections (T : X.Modules) :=
  chartSections (⊤ : X.Opens) T

def nativeActualGlobalSectionBaseModule (a : R →+* chartRing (⊤ : X.Opens)) (T : X.Modules) :
    Module R (NativeActualGlobalSections T) :=
  Module.compHom (NativeActualGlobalSections T) a

def nativeActualGlobalSectionBaseMap (a : R →+* chartRing (⊤ : X.Opens))
    {M T : X.Modules} (f : M ⟶ T) :
    letI := nativeActualGlobalSectionBaseModule a M
    letI := nativeActualGlobalSectionBaseModule a T
    NativeActualGlobalSections M →ₗ[R] NativeActualGlobalSections T := by
  letI := nativeActualGlobalSectionBaseModule a M
  letI := nativeActualGlobalSectionBaseModule a T
  let F := (f.val.app (op (⊤ : X.Opens))).hom
  exact {
    toFun := F
    map_add' := F.map_add
    map_smul' := fun r x => F.map_smul (a r) x }

theorem nativeActualGlobalSectionBaseMap_apply (a : R →+* chartRing (⊤ : X.Opens))
    {M T : X.Modules} (f : M ⟶ T) (x : NativeActualGlobalSections M) :
    nativeActualGlobalSectionBaseMap a f x = f.val.app (op (⊤ : X.Opens)) x := rfl

theorem nativeActualGlobalSectionBaseMap_comp_apply (a : R →+* chartRing (⊤ : X.Opens))
    {M N T : X.Modules} (f : M ⟶ N) (g : N ⟶ T) (x : NativeActualGlobalSections M) :
    nativeActualGlobalSectionBaseMap a (f ≫ g) x =
      nativeActualGlobalSectionBaseMap a g (nativeActualGlobalSectionBaseMap a f x) := rfl

#print axioms nativeActualGlobalSectionBaseMap
#print axioms nativeActualGlobalSectionBaseMap_apply
#print axioms nativeActualGlobalSectionBaseMap_comp_apply
end HigherReconstruction.D5ActualAffine
end
