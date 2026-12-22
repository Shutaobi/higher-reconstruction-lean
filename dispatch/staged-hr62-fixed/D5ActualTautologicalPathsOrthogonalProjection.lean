import D5ActualTautologicalColumns

/-! If a genuine path ends in an idempotent corner orthogonal to
the original marked e₀, its actual chart column has zero original
O-coordinate. The direction is path ≫ e₀, not e₀ ≫ path. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualPath_projection_zero_of_marked_orthogonal
    (j₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
    (e₀ a : T ⟶ T) (split : j₀ ≫ p₀ = 𝟙 (nativeStructureModule X))
    (mark : p₀ ≫ j₀ = e₀) (orth : a ≫ e₀ = 0) :
    a ≫ p₀ = 0 := by
  have read : (a ≫ e₀) ≫ p₀ = a ≫ p₀ := by
    rw [← mark]
    simp only [Category.assoc, split, Category.comp_id]
  rw [← read, orth, zero_comp]

theorem nativeActualTautologicalColumn_projection_zero_of_marked_orthogonal
    (j₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
    (e₀ a : T ⟶ T) (V : X.Opens)
    (split : j₀ ≫ p₀ = 𝟙 (nativeStructureModule X))
    (mark : p₀ ≫ j₀ = e₀) (orth : a ≫ e₀ = 0) :
    p₀.val.app (op V) (nativeActualTautologicalColumn j₀ a V) = 0 := by
  let E := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.val (op V)
  have h : E.map (a ≫ p₀) = 0 := by
    rw [nativeActualPath_projection_zero_of_marked_orthogonal j₀ p₀ e₀ a split mark orth,
      Functor.map_zero]
  change (E.map (a ≫ p₀)).hom (j₀.val.app (op V) (1 : chartRing V)) = 0
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply]

#print axioms nativeActualPath_projection_zero_of_marked_orthogonal
#print axioms nativeActualTautologicalColumn_projection_zero_of_marked_orthogonal
end HigherReconstruction.D5ActualAffine
end
