import D5ActualSectionsRestrictionOver

/-! The literal structure ring square on two arbitrary original opens
comes from the actual morphism's map of structure presheaves, with no
choice of affine presentation or local scalar action. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem nativeActualStructurePullback_face_restriction
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U V : X.Opens) (h : V ≤ U)
    (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U) (r : chartRing U) :
    (g.app V).hom (nativeActualOpenRingRestriction U V h r) =
      nativeActualOpenRingRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' ((g.app U).hom r) := by
  let i : op U ⟶ op V := (homOfLE h).op
  let j : op (g ⁻¹ᵁ U) ⟶ op (g ⁻¹ᵁ V) := (homOfLE h').op
  have hj : ((TopologicalSpace.Opens.map g.base).map i.unop).op = j := Subsingleton.elim _ _
  have natural := g.naturality i
  rw [hj] at natural
  exact congrArg (fun k : X.presheaf.obj (op U) ⟶ Y.presheaf.obj (op (g ⁻¹ᵁ V)) => k.hom r) natural

#print axioms nativeActualStructurePullback_face_restriction
end HigherReconstruction.D5ActualAffine
end
