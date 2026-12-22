import HigherReconstruction.HR67SameFMarkedLineQuotientChartProjection
import D5ActualMarkedBasisFromChartProjections
import D5ActualMarkedScalarBasisGlueProjection

/-! Glue the inverse of the literal composite O → P → L using the
same supplied affine trivializations and true principal restrictions.
This is the right-arrow consumer of the one-curve extension only,
not an existence theorem for that extension or the degree-one line. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory Opposite

universe u v
variable {X : Scheme.{u}} {I : Type v} {A : I → CommRingCat.{u}}
  (κ : ∀ i : I, Spec (A i) ⟶ X) [∀ i : I, IsOpenImmersion (κ i)]
variable {P L : X.Modules}

theorem nativeActualRankOneQuotientIso (cover : (⨆ i : I, (κ i).opensRange) = ⊤)
    (e : nativeStructureModule X ≅ P) (q : P ⟶ L)
    (c : ∀ i, chartSections (κ i).opensRange L ≃ₗ[chartRing (κ i).opensRange]
      chartRing (κ i).opensRange)
    (surj : ∀ i, Function.Surjective (q.val.app (op (κ i).opensRange)).hom)
    (modLoc : ∀ b : Σ i : I, A i, NativeActualModuleLocalizes (κ b.1).opensRange
      (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2)
      L (nativeActualAtlasBasicPowers κ b)) :
    ∃ h : nativeStructureModule X ≅ L, h.hom = e.hom ≫ q := by
  let proofAt (i : I) := nativeActualRankOneQuotientChartProjection (κ i).opensRange e q (c i) (surj i)
  let proj (i : I) := (proofAt i).choose
  let B := NativeActualMarkedScalarBasis.fromActualChartProjections κ cover (e.hom ≫ q) (𝟙 L)
    proj (fun i => (proofAt i).choose_spec.1) (fun i => (proofAt i).choose_spec.2) modLoc
  exact ⟨{ hom := e.hom ≫ q
           inv := B.gluedProjection
           hom_inv_id := B.gluedProjection_split
           inv_hom_id := B.gluedProjection_mark }, rfl⟩

#print axioms nativeActualRankOneQuotientIso
end HigherReconstruction.D5ActualAffine
end
