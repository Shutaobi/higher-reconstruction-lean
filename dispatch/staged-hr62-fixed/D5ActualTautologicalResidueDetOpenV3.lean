import D5ActualChartResidueFiberCoordinates
import D5ActualTautologicalPointwisePrincipal

/-! Evaluate genuine sheaf words on the actual chart fiber obtained by
tensoring its original section module with κ(x). The pure-tensor formula
identifies these literal evaluations with the actual chart columns.
A basis of them detects the corresponding true D(det) at x. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I]

def nativeActualChartResidueWord
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A) (a : T ⟶ T) :
    letI : Algebra ((X.presheaf.obj (op j.opensRange))) (nativeActualChartResidueField x) :=
      nativeActualChartResidueAlgebra j x
    Module.End (nativeActualChartResidueField x)
      (nativeActualChartResidueField x ⊗[(X.presheaf.obj (op j.opensRange))] chartSections j.opensRange T) := by
  let K := nativeActualChartResidueField x
  letI : Algebra ((X.presheaf.obj (op j.opensRange))) K := nativeActualChartResidueAlgebra j x
  exact TensorProduct.AlgebraTensorModule.map (LinearMap.id : K →ₗ[K] K)
    (evalLinear j.opensRange T a)

theorem nativeActualChartResidueWord_reads_column
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (j₀ : nativeStructureModule X ⟶ T) (a : T ⟶ T) :
    letI : Algebra ((X.presheaf.obj (op j.opensRange))) (nativeActualChartResidueField x) :=
      nativeActualChartResidueAlgebra j x
    nativeActualChartResidueWord j x a
        ((1 : nativeActualChartResidueField x) ⊗ₜ[(X.presheaf.obj (op j.opensRange))]
          j₀.val.app (op j.opensRange) (1 : (X.presheaf.obj (op j.opensRange)))) =
      (1 : nativeActualChartResidueField x) ⊗ₜ[(X.presheaf.obj (op j.opensRange))]
        nativeActualTautologicalColumn j₀ a j.opensRange := by
  simp only [nativeActualChartResidueWord, TensorProduct.AlgebraTensorModule.map_tmul,
    LinearMap.id_apply, nativeActualTautologicalColumn]

theorem nativeActualTautologicalPoint_of_actualResidueBasis
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (F : chartSections j.opensRange T ≃ₗ[(X.presheaf.obj (op j.opensRange))] (I → (X.presheaf.obj (op j.opensRange)))) :
    let K := nativeActualChartResidueField x
    letI : Algebra ((X.presheaf.obj (op j.opensRange))) K := nativeActualChartResidueAlgebra j x
    ∀ (b : Module.Basis I K (K ⊗[(X.presheaf.obj (op j.opensRange))] chartSections j.opensRange T)),
      (∀ k, b k = (1 : K) ⊗ₜ[(X.presheaf.obj (op j.opensRange))]
        nativeActualTautologicalColumn j₀ (word k) j.opensRange) →
      j.base x ∈ nativeActualChartOwnSectionOpen j
        (nativeActualTautologicalMatrix j.opensRange j₀ word F).det := by
  intro K inst b hb
  let E := nativeActualChartResidueCoordinates j x F
  refine nativeActualTautologicalPoint_on_actualDetOpen j x (algebraMap A K)
    (nativeActualChartResidueField_point_ker x) j₀ word F (b.map E) ?_
  intro i k
  rw [Module.Basis.map_apply, hb k]
  exact nativeActualChartResidueCoordinates_reads j x F _ i

#print axioms nativeActualChartResidueWord_reads_column
#print axioms nativeActualTautologicalPoint_of_actualResidueBasis
end HigherReconstruction.D5ActualAffine
end
