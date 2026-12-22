import HigherReconstruction.HR67SameFFiniteCechBaseCutCochainIso

/-! The categorical square-zero identity for the actual pushed
differentials. At each base open these are the original evaluated
maps of 9836, not an alternate tuple model. No exactness is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechPushedDifferential_square (f : X ⟶ Spec R) (n : ℕ) :
    (nativeSameFActualModuleDirectImageFunctor f).map
        (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
      (nativeSameFActualModuleDirectImageFunctor f).map
        (nativeSameFFiniteStructureCechSheafDifferential X (n + 1)) = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let d := nativeSameFFiniteCechBasePushedDelta f W.unop n
  let e := nativeSameFFiniteCechBasePushedDelta f W.unop (n + 1)
  change e (d x) = 0
  have h : e.comp d = 0 := nativeSameFFiniteCechBasePushedDelta_square f W.unop n
  exact DFunLike.congr_fun h x

#print axioms nativeSameFFiniteCechPushedDifferential_square
end HigherReconstruction.D5ActualAffine
end
