import HROriginalKMPrincipalRingScheme

/-! An actual affine open presented by a literal Spec open immersion
with the stated range. This avoids an uncompiled IsAffineOpen library
for the named finite principal intersections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u

structure NativeActualSpecOpenPresentation {X : Scheme.{u}} (W : X.Opens) where
  A : CommRingCat.{u}
  incl : Spec A ⟶ X
  isOpen : IsOpenImmersion incl
  range : Set.range incl.base = W.carrier

def nativeActualSpecOpenPresentation_of_principal_preimage
    {X : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (hd : W ≤ j.opensRange) (d : A)
    (pre : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen d) : NativeActualSpecOpenPresentation W := by
  let l := exactPrincipalSpec d
  letI : IsOpenImmersion l := exactPrincipalSpec_open d
  have hRange : Set.range l.base = (PrimeSpectrum.basicOpen d).carrier := exactPrincipalSpec_range d
  refine ⟨CommRingCat.of (Localization.Away d), l ≫ j, inferInstance, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have h0 : l.base y ∈ j ⁻¹ᵁ W := by
      rw [pre]
      change l.base y ∈ (PrimeSpectrum.basicOpen d).carrier
      rw [← hRange]
      exact ⟨y,rfl⟩
    change j.base (l.base y) ∈ W at h0
    rw [Scheme.comp_base_apply] at hy
    exact hy ▸ h0
  · intro hx
    obtain ⟨z, hz⟩ := hd hx
    have hs : z ∈ j ⁻¹ᵁ W := by
      change j.base z ∈ W
      exact hz.symm ▸ hx
    rw [pre] at hs
    change z ∈ (PrimeSpectrum.basicOpen d).carrier at hs
    rw [← hRange] at hs
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, ?_⟩
    rw [Scheme.comp_base_apply, hy, hz]

#print axioms nativeActualSpecOpenPresentation_of_principal_preimage
end HigherReconstruction.D5ActualAffine
end
