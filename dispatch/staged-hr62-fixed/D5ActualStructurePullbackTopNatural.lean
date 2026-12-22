import D5ActualSectionsRestrictionOver

/-! Restrict a genuine global structure section and pull it back, or
pull it back by the same scheme map at the top and then restrict.
These are the same section by naturality of the actual map g.app. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem nativeActualStructurePullback_top_restriction
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) (r : chartRing (⊤ : X.Opens)) :
    (g.app U).hom (nativeActualOpenRingRestriction ⊤ U le_top r) =
      nativeActualOpenRingRestriction ⊤ (g ⁻¹ᵁ U) le_top (g.appTop.hom r) := by
  let i : op (⊤ : X.Opens) ⟶ op U := (homOfLE (le_top : U ≤ ⊤)).op
  let j : op (⊤ : Y.Opens) ⟶ op (g ⁻¹ᵁ U) := (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
  have hj : ((TopologicalSpace.Opens.map g.base).map i.unop).op = j := Subsingleton.elim _ _
  have natural := g.naturality i
  rw [hj] at natural
  exact congrArg (fun k : X.presheaf.obj (op (⊤ : X.Opens)) ⟶ Y.presheaf.obj (op (g ⁻¹ᵁ U)) =>
    k.hom r) natural

#print axioms nativeActualStructurePullback_top_restriction
end HigherReconstruction.D5ActualAffine
end
