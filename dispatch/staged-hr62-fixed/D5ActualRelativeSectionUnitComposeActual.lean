import D5ActualRelativeSectionUnit

/-! The two exact successive sheaf units give one unit on the
literal composite. On each actual open this is precisely the
first section map followed by the second, with the genuine
composite structure-ring map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {k : Z ⟶ Y}
variable {T₀ : X.Modules} {T₁ : Y.Modules} {T₂ : Z.Modules}

def composeActual
    (η : NativeActualRelativeSectionUnit g T₀ T₁)
    (ξ : NativeActualRelativeSectionUnit k T₁ T₂) :
    NativeActualRelativeSectionUnit (k ≫ g) T₀ T₂ where
  nat := η.nat ≫ whiskerLeft (TopologicalSpace.Opens.map g.base).op ξ.nat
  smul_app W r x := by
    let V := g ⁻¹ᵁ W
    let q : Y.presheaf.obj (op V) := (g.app W).hom r
    let y : chartSections V T₁ := η.nat.app (op W) x
    change ξ.nat.app (op V) (η.nat.app (op W) (r • x)) =
      ((k ≫ g).app W).hom r • ξ.nat.app (op V) y
    have e : η.nat.app (op W) (r • x) = q • y := η.smul_app W r x
    rw [e]
    exact ξ.smul_app V q y

theorem composeActual_reads
    (η : NativeActualRelativeSectionUnit g T₀ T₁)
    (ξ : NativeActualRelativeSectionUnit k T₁ T₂)
    (W : X.Opens) (x : chartSections W T₀) :
    (composeActual η ξ).nat.app (op W) x =
      ξ.nat.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x) :=
  rfl

#print axioms composeActual
#print axioms composeActual_reads
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
