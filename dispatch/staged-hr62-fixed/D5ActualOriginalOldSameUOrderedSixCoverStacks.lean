import D5ActualOriginalOldSameUOrderedSixFaceSpec

/-! The genuine old cover is the inverse image of the actual ordered
six cover, under its same two isomorphisms. The affine information
concerns its actual nonempty finite support intersections only. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOrderedSixCover_covers :
    (⨆ a, nativeD5OriginalOldSameUOrderedSixCover K a) = ⊤ := by
  apply top_unique
  intro x _
  let e₁ := (nativeD5IndependentOldActualGraphInput K).independentIso
  let e₂ := nativeToIndependentOldRawIso K
  let y : literalSixChartScheme K := e₂.inv.base (e₁.inv.base x)
  have hy : y ∈ (⊤ : (literalSixChartScheme K).Opens) := by trivial
  have q : y ∈ ⨆ a, nativeD5OriginalSixOrderedAtlas K a :=
    (nativeD5OriginalSixOrderedAtlas_cover K).symm ▸ hy
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp q
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ha⟩

theorem nativeD5OriginalOldSameUOrderedSixCover_affine_intersections
    (n : ℕ) (t : Fin (n + 1) → Fin 6) :
    Nonempty (NativeActualSpecOpenPresentation
      (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) (Finset.univ.image t))) := by
  classical
  let s : Finset (Fin 6) := Finset.univ.image t
  have h : s.Nonempty := ⟨t 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  exact ⟨nativeD5OriginalOldSameUOrderedSixFaceSpec K s h⟩

#print axioms nativeD5OriginalOldSameUOrderedSixCover_covers
#print axioms nativeD5OriginalOldSameUOrderedSixCover_affine_intersections
end HigherReconstruction.D5ActualAffine
end
