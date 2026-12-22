import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! At every actual base open the evaluation of the chosen direct image
is evaluation on the very same preimage followed by restriction along
the original scalar map `f.app W`. The identity of sections also identifies
the maps; this is not a new pushforward functor. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeSameFActualModuleDirectImage_evalRestrictIso (f : Y ⟶ X) (W : X.Opens) :
    nativeSameFActualModuleDirectImageFunctor f ⋙
      SheafOfModules.evaluation X.ringCatSheaf (op W) ≅
    SheafOfModules.evaluation Y.ringCatSheaf (op (f ⁻¹ᵁ W)) ⋙
      ModuleCat.restrictScalars.{u} (f.app W).hom := by
  refine NatIso.ofComponents (fun M => Iso.refl _) ?_
  intro M N g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

#print axioms nativeSameFActualModuleDirectImage_evalRestrictIso
end HigherReconstruction.D5ActualAffine
end
