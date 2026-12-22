import D5ActualTautologicalColumns
import D5ActualTautologicalColumnDeterminant

/-! If a genuine matrix of the original evaluated path sections is
invertible in the actual chart O-ring, its columns give a basis of
sections of that very same tautological sheaf. Later comparisons may
identify this same sheaf with the original chosen dual bundle. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualTautologicalColumns_basis_of_unit
    (W : X.Opens) (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (F : chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W)))
    (C : Matrix I I (X.presheaf.obj (op W))) (hC : IsUnit C.det)
    (read : ∀ i j, F (nativeActualTautologicalColumn j₀ (word j) W) i = C i j) :
    ∃ b : Module.Basis I (X.presheaf.obj (op W)) (chartSections W T),
      ∀ j, b j = nativeActualTautologicalColumn j₀ (word j) W := by
  obtain ⟨b, hb⟩ := actualUnitMatrix_columns_basis C hC
  refine ⟨b.map F.symm, ?_⟩
  intro j
  apply F.injective
  rw [Module.Basis.map_apply, F.apply_symm_apply]
  funext i
  exact (hb i j).trans (read i j).symm

theorem nativeActualTautologicalColumnFrames_restrict
    (U W : X.Opens) (h : W ≤ U)
    (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (u : Module.Basis I (X.presheaf.obj (op U)) (chartSections U T))
    (w : Module.Basis I (X.presheaf.obj (op W)) (chartSections W T))
    (hu : ∀ i, u i = nativeActualTautologicalColumn j₀ (word i) U)
    (hw : ∀ i, w i = nativeActualTautologicalColumn j₀ (word i) W) :
    ∀ i, nativeActualSectionsRestriction U W h T (u i) = w i := by
  intro i
  rw [hu i, hw i]
  exact nativeActualTautologicalColumn_restrict j₀ (word i) U W h

#print axioms nativeActualTautologicalColumns_basis_of_unit
#print axioms nativeActualTautologicalColumnFrames_restrict
end HigherReconstruction.D5ActualAffine
end
