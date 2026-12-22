import D5ActualTautologicalSelectPathDetOpen
import D5ActualChartResidueProjection
import D5ActualSpanningFamilyRetainMark

/-! On the actual fiber, select literal evaluated paths including the
given e₀ path. The genuine projected O coordinate is retained. The
point lies on the corresponding original principal neighborhood. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v w
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I] {J : Type w}

theorem nativeActualTautologicalPoint_exists_markedActualPathDetOpen
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (j₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (split : j₀ ≫ p₀ = 𝟙 (nativeStructureModule X)) (mark : p₀ ≫ j₀ = e₀)
    (word : J → (T ⟶ T)) (root : J) (root_word : word root = e₀)
    (complement : ∀ k ≠ root, p₀.val.app (op j.opensRange)
      (nativeActualTautologicalColumn j₀ (word k) j.opensRange) = 0)
    (F : chartSections j.opensRange T ≃ₗ[X.presheaf.obj (op j.opensRange)]
      (I → X.presheaf.obj (op j.opensRange)))
    (zeroGenerated :
      let R := X.presheaf.obj (op j.opensRange)
      let K := nativeActualChartResidueField x
      letI : Algebra R K := nativeActualChartResidueAlgebra j x
      Submodule.span K (Set.range (fun k => nativeActualChartResidueWord j x (word k)
        ((1 : K) ⊗ₜ[R] j₀.val.app (op j.opensRange) (1 : R)))) = ⊤) :
    let R := X.presheaf.obj (op j.opensRange)
    let K := nativeActualChartResidueField x
    letI : Algebra R K := nativeActualChartResidueAlgebra j x
    ∃ (s : I → J) (b : Module.Basis I K (K ⊗[R] chartSections j.opensRange T)) (i₀ : I),
      Function.Injective s ∧ s i₀ = root ∧
        (∀ i, b i = (1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ (word (s i)) j.opensRange) ∧
        (nativeActualChartResidueProjection j x p₀ (b i₀) = 1) ∧
        (∀ i ≠ i₀, nativeActualChartResidueProjection j x p₀ (b i) = 0) ∧
        j.base x ∈ nativeActualChartOwnSectionOpen j
          (nativeActualTautologicalMatrix j.opensRange j₀ (word ∘ s) F).det := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  let v (k : J) : K ⊗[R] chartSections j.opensRange T :=
    (1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ (word k) j.opensRange
  let p : (K ⊗[R] chartSections j.opensRange T) →ₗ[K] K :=
    nativeActualChartResidueProjection j x p₀
  have gen : Submodule.span K (Set.range v) = ⊤ := by
    change Submodule.span K (Set.range (fun k => nativeActualChartResidueWord j x (word k)
      ((1 : K) ⊗ₜ[R] j₀.val.app (op j.opensRange) (1 : R)))) = ⊤ at zeroGenerated
    simpa only [nativeActualChartResidueWord_reads_column] using zeroGenerated
  have pOne : p (v root) = 1 := by
    change nativeActualChartResidueProjection j x p₀
      ((1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ (word root) j.opensRange) = 1
    rw [root_word]
    exact nativeActualChartResidueProjection_reads_original_e0 j x j₀ p₀ e₀ split mark
  have pOthers (k : J) (h : k ≠ root) : p (v k) = 0 := by
    change nativeActualChartResidueProjection j x p₀
      ((1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ (word k) j.opensRange) = 0
    rw [nativeActualChartResidueProjection_reads, complement k h, map_zero]
  let ref := (Pi.basisFun K I).map (nativeActualChartResidueCoordinates j x F).symm
  obtain ⟨s, b, i₀, hi, sr, bRead, e0Read, othersRead⟩ :=
    actualSpanningFamily_select_retaining_mark ref v root p pOne pOthers gen
  exact ⟨s, b, i₀, hi, sr, bRead, e0Read, othersRead,
    nativeActualTautologicalPoint_of_actualResidueBasis j x j₀ (word ∘ s) F b bRead⟩

#print axioms nativeActualTautologicalPoint_exists_markedActualPathDetOpen
end HigherReconstruction.D5ActualAffine
end
