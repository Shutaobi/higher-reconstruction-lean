import D5ActualSchemeStalkPointProductModules
import D5ActualSchemePointProductSheafness

/-! The genuine scheme-module term for the point-product construction.
Its ordinary restriction surjectivity is read from that exact point
product. This does not say that its stalk modules or the resulting
sheaf are injective. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualSchemeStalkPointProductSheaf (I : NativeActualSchemeStalkModuleFamily X) : X.Modules := by
  refine ⟨nativeActualSchemeStalkPointProductModules I, ?_⟩
  rw [nativeActualSchemeStalkPointProductModules_presheaf]
  exact nativeActualSchemePointProductPresheaf_isSheaf (nativeActualSchemeStalkPointGroups I)

theorem nativeActualSchemeStalkPointProductSheaf_presheaf (I : NativeActualSchemeStalkModuleFamily X) :
    (nativeActualSchemeStalkPointProductSheaf I).val.presheaf =
      nativeActualSchemePointProductPresheaf (nativeActualSchemeStalkPointGroups I) :=
  nativeActualSchemeStalkPointProductModules_presheaf I

theorem nativeActualSchemeStalkPointProductSheaf_map_surjective (I : NativeActualSchemeStalkModuleFamily X)
    {U V : X.Opensᵒᵖ} (f : U ⟶ V) :
    Function.Surjective (fun z : (nativeActualSchemeStalkPointProductSheaf I).val.presheaf.obj U =>
      (nativeActualSchemeStalkPointProductSheaf I).val.presheaf.map f z) :=
  nativeActualSchemePointProductPresheaf_map_surjective (nativeActualSchemeStalkPointGroups I) f

#print axioms nativeActualSchemeStalkPointProductSheaf
#print axioms nativeActualSchemeStalkPointProductSheaf_presheaf
#print axioms nativeActualSchemeStalkPointProductSheaf_map_surjective
end HigherReconstruction.D5ActualAffine
end
