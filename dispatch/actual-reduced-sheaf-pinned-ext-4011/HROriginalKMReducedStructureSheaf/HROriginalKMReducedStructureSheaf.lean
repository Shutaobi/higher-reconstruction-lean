import Mathlib.AlgebraicGeometry.Gluing

/-! Nilpotents in the exact structure sheaf vanish if every stalk is a
domain. This is a sheaf separation argument, not a topological density
substitute. It can be combined with the actual source irreducibility. -/
open AlgebraicGeometry CategoryTheory Opposite
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMReducedStructureSheaf
universe u

theorem schemeSections_reduced_of_stalkDomains (X : Scheme.{u})
    (H : ∀ x : X, IsDomain (X.presheaf.stalk x)) (U : X.Opens) :
    IsReduced Γ(X, U) := by
  refine ⟨fun s hs => ?_⟩
  refine TopCat.Presheaf.section_ext X.sheaf U s 0 ?_
  intro x hx
  letI : IsDomain (X.presheaf.stalk x) := H x
  let g : Γ(X, U) →+* X.presheaf.stalk x := (X.presheaf.germ U x hx).hom
  change g s = g 0
  rw [map_zero]
  exact (hs.map g).eq_zero

#print axioms schemeSections_reduced_of_stalkDomains
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMReducedStructureSheaf
