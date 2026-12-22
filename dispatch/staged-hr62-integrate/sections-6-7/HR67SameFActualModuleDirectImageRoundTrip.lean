import HigherReconstruction.HR67SameFActualModuleDirectImageIdentity
import HigherReconstruction.HR67SameFActualModuleDirectImagePostcompose
import HigherReconstruction.HR67SameFActualModuleDirectImageCompositeIso

/-! For a given scheme isomorphism, compose the literal identity
comparison with the two actual direct images. The resulting round
trip is natural on the same sheaf morphisms, in either direction of
the given scheme isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

private def nativeSameFActualModuleDirectImageAlongEqIso
    {X Y : Scheme.{u}} {g g' : Y ⟶ X} (p : g = g') (M : Y.Modules) :
    nativeActualModuleDirectImage g M ≅ nativeActualModuleDirectImage g' M :=
  eqToIso (congrArg (fun t : Y ⟶ X => nativeActualModuleDirectImage t M) p)

private theorem nativeSameFActualModuleDirectImageAlongEqIso_naturality
    {X Y : Scheme.{u}} {g g' : Y ⟶ X} (p : g = g') {M N : Y.Modules}
    (v : M ⟶ N) :
    nativeSameFActualModuleDirectImageMap g v ≫
        (nativeSameFActualModuleDirectImageAlongEqIso p N).hom =
      (nativeSameFActualModuleDirectImageAlongEqIso p M).hom ≫
        nativeSameFActualModuleDirectImageMap g' v := by
  cases p
  simp [nativeSameFActualModuleDirectImageAlongEqIso]

variable {X Y : Scheme.{u}} (e : Y ≅ X)

def nativeSameFActualModuleDirectImageRoundTrip (M : X.Modules) :
    M ≅ nativeActualModuleDirectImage e.hom (nativeActualModuleDirectImage e.inv M) :=
  ((nativeSameFActualModuleDirectImageIdentityIso M).trans
    (nativeSameFActualModuleDirectImageAlongEqIso e.inv_hom_id.symm M)).trans
      (nativeSameFActualModuleDirectImageCompositeIso e.hom e.inv M)

theorem nativeSameFActualModuleDirectImageRoundTrip_naturality {M N : X.Modules}
    (v : M ⟶ N) :
    v ≫ (nativeSameFActualModuleDirectImageRoundTrip e N).hom =
      (nativeSameFActualModuleDirectImageRoundTrip e M).hom ≫
        nativeSameFActualModuleDirectImageMap e.hom
          (nativeSameFActualModuleDirectImageMap e.inv v) := by
  let i (P : X.Modules) := nativeSameFActualModuleDirectImageIdentityIso P
  let a (P : X.Modules) := nativeSameFActualModuleDirectImageAlongEqIso e.inv_hom_id.symm P
  let c (P : X.Modules) := nativeSameFActualModuleDirectImageCompositeIso e.hom e.inv P
  let v₀ := nativeSameFActualModuleDirectImageMap (𝟙 X) v
  let v₁ := nativeSameFActualModuleDirectImageMap (e.inv ≫ e.hom) v
  let v₂ := nativeSameFActualModuleDirectImageMap e.hom (nativeSameFActualModuleDirectImageMap e.inv v)
  have h₀ : v ≫ (i N).hom = (i M).hom ≫ v₀ := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  have h₁ : v₀ ≫ (a N).hom = (a M).hom ≫ v₁ :=
    nativeSameFActualModuleDirectImageAlongEqIso_naturality e.inv_hom_id.symm v
  have h₂ : v₁ ≫ (c N).hom = (c M).hom ≫ v₂ := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  change v ≫ (((i N).hom ≫ (a N).hom) ≫ (c N).hom) =
    (((i M).hom ≫ (a M).hom) ≫ (c M).hom) ≫ v₂
  calc
    _ = ((v ≫ (i N).hom) ≫ (a N).hom) ≫ (c N).hom := by
      simp only [Category.assoc]
    _ = ((i M).hom ≫ (v₀ ≫ (a N).hom)) ≫ (c N).hom := by
      simp only [h₀, Category.assoc]
    _ = ((i M).hom ≫ (a M).hom) ≫ (v₁ ≫ (c N).hom) := by
      simp only [h₁, Category.assoc]
    _ = _ := by simp only [h₂, Category.assoc]

#print axioms nativeSameFActualModuleDirectImageRoundTrip
#print axioms nativeSameFActualModuleDirectImageRoundTrip_naturality
end HigherReconstruction.D5ActualAffine
end
