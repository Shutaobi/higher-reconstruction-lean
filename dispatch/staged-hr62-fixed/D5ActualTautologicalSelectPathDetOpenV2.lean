import D5ActualTautologicalResidueDetOpen
import D5ActualSpanningFamilyReferenceBasis

/-! Select finite paths at a true original point from the actual
0-generated fiber. The existing chart frame fixes the rank, not the
new path choices. Their determinant cuts an actual neighborhood in
this same original chart. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v w
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I] {J : Type w}

theorem nativeActualTautologicalPoint_exists_actualPathDetOpen
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (j₀ : nativeStructureModule X ⟶ T) (word : J → (T ⟶ T))
    (F : chartSections j.opensRange T ≃ₗ[(X.presheaf.obj (op j.opensRange))] (I → (X.presheaf.obj (op j.opensRange))))
    (zeroGenerated :
      let K := nativeActualChartResidueField x
      letI : Algebra ((X.presheaf.obj (op j.opensRange))) K := nativeActualChartResidueAlgebra j x
      Submodule.span K (Set.range (fun k => nativeActualChartResidueWord j x (word k)
        ((1 : K) ⊗ₜ[(X.presheaf.obj (op j.opensRange))] j₀.val.app (op j.opensRange) (1 : (X.presheaf.obj (op j.opensRange)))))) = ⊤) :
    ∃ s : I → J, Function.Injective s ∧ j.base x ∈ nativeActualChartOwnSectionOpen j
      (nativeActualTautologicalMatrix j.opensRange j₀ (word ∘ s) F).det := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  let v (k : J) : K ⊗[R] chartSections j.opensRange T :=
    (1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ (word k) j.opensRange
  have gen : Submodule.span K (Set.range v) = ⊤ := by
    change Submodule.span K (Set.range (fun k => nativeActualChartResidueWord j x (word k)
      ((1 : K) ⊗ₜ[R] j₀.val.app (op j.opensRange) (1 : R)))) = ⊤ at zeroGenerated
    simpa only [nativeActualChartResidueWord_reads_column] using zeroGenerated
  let frame := (Pi.basisFun K I).map (nativeActualChartResidueCoordinates j x F).symm
  obtain ⟨s, b, hinj, hread⟩ := actualSpanningFamily_select_on_reference_index frame v gen
  exact ⟨s, hinj, nativeActualTautologicalPoint_of_actualResidueBasis j x j₀ (word ∘ s) F b hread⟩

#print axioms nativeActualTautologicalPoint_exists_actualPathDetOpen
end HigherReconstruction.D5ActualAffine
end
