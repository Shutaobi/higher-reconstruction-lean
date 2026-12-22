import D5ActualAtlasFiniteIntersectionPreimage
import D5ActualSpecFinitePrincipalIntersection

/-! Split 1782 principal chart source. All opens and maps are the literal originals. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v

theorem nativeAtlasFiniteIntersection_preimage_eq_principal
    {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}} (j : Spec A ⟶ X)
    (U : I → X.Opens) (s : Finset I) (d : I → A)
    (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    j ⁻¹ᵁ (nativeAtlasFiniteIntersection U s) =
      PrimeSpectrum.basicOpen (∏ i ∈ s, d i) := by
  rw [nativeAtlasFiniteIntersection_preimage]
  calc
    _ = nativeAtlasFiniteIntersection (X:=Spec A) (fun i => PrimeSpectrum.basicOpen (d i)) s :=
      Finset.inf_congr rfl principal
    _ = _ := nativeSpec_finitePrincipalIntersection A d s


#print axioms nativeAtlasFiniteIntersection_preimage_eq_principal
end HigherReconstruction.D5ActualAffine
end
