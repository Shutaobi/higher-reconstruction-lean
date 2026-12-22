import Mathlib.AlgebraicGeometry.OpenImmersion

/-! A chosen actual open pair-pullback gives the literal principal
preimage in the parent affine chart. The equality is about the same
schemes and arrows; no unmarked replacement of the overlap is used. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem nativeActualPrincipalPairPreimage
    {R : CommRingCat.{u}} {X Y Z : Scheme.{u}}
    (j : Spec R ⟶ X) (k : Y ⟶ X) [IsOpenImmersion k]
    {l : Z ⟶ Spec R} {r : Z ⟶ Y} [IsOpenImmersion l]
    (pair : IsPullback l r j k) (d : R)
    (read : Set.range l.base = (↑(PrimeSpectrum.basicOpen d) : Set (PrimeSpectrum R))) :
    j ⁻¹ᵁ k.opensRange = PrimeSpectrum.basicOpen d := by
  have full : r ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ := TopologicalSpace.Opens.ext Set.preimage_univ
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback pair.flip (⊤ : Y.Opens)
  rw [full, l.image_top_eq_opensRange, k.image_top_eq_opensRange] at h
  exact h.symm.trans (TopologicalSpace.Opens.ext read)

#print axioms nativeActualPrincipalPairPreimage
end HigherReconstruction.D5ActualAffine
end
