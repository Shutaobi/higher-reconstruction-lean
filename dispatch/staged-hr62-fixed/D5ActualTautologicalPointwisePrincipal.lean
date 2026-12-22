import D5ActualChartInvertOwnSection
import D5ActualTautologicalChartBasisCut

/-! The true residue coordinate matrix of chosen paths detects the
principal image containing the actual original point. Their known
frame on the same T then reads these very paths on that principal
image. The residue map has the kernel of that particular point. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualTautologicalPoint_on_actualDetOpen
    {K : Type*} [Field K] (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (q : A →+* K) (pointKer : RingHom.ker q = x.asIdeal)
    (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (F : chartSections j.opensRange T ≃ₗ[X.presheaf.obj (op j.opensRange)]
      (I → X.presheaf.obj (op j.opensRange)))
    (basis : Module.Basis I K (I → K))
    (reads : ∀ i k, basis k i = q ((nativeActualChartRingIso j).hom
      (nativeActualTautologicalMatrix j.opensRange j₀ word F i k))) :
    j.base x ∈ nativeActualChartOwnSectionOpen j
      (nativeActualTautologicalMatrix j.opensRange j₀ word F).det := by
  let C := nativeActualTautologicalMatrix j.opensRange j₀ word F
  let e := nativeActualChartRingIso j
  let scalar := q.comp e.hom.hom
  have nz : scalar C.det ≠ 0 := actualMatrix_residue_basis_det_nonzero scalar C basis reads
  have xIn : x ∈ PrimeSpectrum.basicOpen (e.hom C.det) := by
    change e.hom C.det ∉ x.asIdeal
    rw [← pointKer]
    exact nz
  exact ⟨x, xIn, rfl⟩

theorem nativeActualTautologicalColumns_basis_on_ownDetOpen
    (j : Spec A ⟶ X) [IsOpenImmersion j]
    (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (F : chartSections j.opensRange T ≃ₗ[X.presheaf.obj (op j.opensRange)]
      (I → X.presheaf.obj (op j.opensRange))) :
    let C := nativeActualTautologicalMatrix j.opensRange j₀ word F
    let a := (nativeActualChartRingIso j).hom C.det
    let W := nativeActualChartOwnSectionOpen j C.det
    let h : W ≤ j.opensRange := nativeActualChartBasicOpen_le j a
    ∀ (G : chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W))),
      (∀ x i, G (nativeActualSectionsRestriction j.opensRange W h T x) i =
        (X.presheaf.map (homOfLE h).op).hom (F x i)) →
      ∃ b : Module.Basis I (X.presheaf.obj (op W)) (chartSections W T),
        ∀ k, b k = nativeActualTautologicalColumn j₀ (word k) W := by
  intro C a W h G sameFrame
  exact nativeActualTautologicalColumns_basis_on_cut j.opensRange W h j₀ word F G sameFrame
    (nativeActualChartOwnSectionOpen_unit j C.det)

#print axioms nativeActualTautologicalPoint_on_actualDetOpen
#print axioms nativeActualTautologicalColumns_basis_on_ownDetOpen
end HigherReconstruction.D5ActualAffine
end
