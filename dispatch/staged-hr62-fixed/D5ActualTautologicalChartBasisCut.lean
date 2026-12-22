import D5ActualTautologicalChartBasis

/-! Transfer the actual chosen path coordinates to a genuine smaller
open. If the very same source determinant is a unit after the literal
structure-ring restriction, the selected actual sections are a basis
there. The coordinate naturality is checked for the old true frames. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} [Fintype I] [DecidableEq I]

def nativeActualTautologicalMatrix
    (U : X.Opens) (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (F : chartSections U T ≃ₗ[X.presheaf.obj (op U)] (I → X.presheaf.obj (op U))) :
    Matrix I I (X.presheaf.obj (op U)) :=
  Matrix.of (fun i j => F (nativeActualTautologicalColumn j₀ (word j) U) i)

theorem nativeActualTautologicalColumns_basis_on_cut
    (U W : X.Opens) (h : W ≤ U) (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (F : chartSections U T ≃ₗ[X.presheaf.obj (op U)] (I → X.presheaf.obj (op U)))
    (G : chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W)))
    (oldFrameFace : ∀ x i, G (nativeActualSectionsRestriction U W h T x) i =
      (X.presheaf.map (homOfLE h).op).hom (F x i))
    (isUnitCut : IsUnit ((X.presheaf.map (homOfLE h).op).hom
      (nativeActualTautologicalMatrix U j₀ word F).det)) :
    ∃ b : Module.Basis I (X.presheaf.obj (op W)) (chartSections W T),
      ∀ j, b j = nativeActualTautologicalColumn j₀ (word j) W := by
  let q := (X.presheaf.map (homOfLE h).op).hom
  let C := nativeActualTautologicalMatrix U j₀ word F
  let D := q.mapMatrix C
  have unit : IsUnit D.det := (q.map_det C) ▸ isUnitCut
  apply nativeActualTautologicalColumns_basis_of_unit W j₀ word G D unit
  intro i j
  change G (nativeActualTautologicalColumn j₀ (word j) W) i =
    q (F (nativeActualTautologicalColumn j₀ (word j) U) i)
  rw [← nativeActualTautologicalColumn_restrict j₀ (word j) U W h]
  exact oldFrameFace _ i

#print axioms nativeActualTautologicalColumns_basis_on_cut
end HigherReconstruction.D5ActualAffine
end
