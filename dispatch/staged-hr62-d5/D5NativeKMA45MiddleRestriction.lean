import D5GeoKMAdjacent45ResidualOverlap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! On the actual A45 local affine transition, the extra middle-chart
condition D(p₄) pulls back to the Cartan-factor condition D(ℓ₄). This
does not claim that the affine models have already been embedded in X_c. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

theorem actual_a45_middle_restriction :
    (Spec.map (CommRingCat.ofHom (adjacent45ForwardHom c i))) ⁻¹ᵁ
      (PrimeSpectrum.basicOpen (a45P4 c i)) =
        PrimeSpectrum.basicOpen (a45Coeff5 c i (headFactor c i 3)) := by
  change TopologicalSpace.Opens.comap (PrimeSpectrum.comap (adjacent45ForwardHom c i))
    (PrimeSpectrum.basicOpen (a45P4 c i)) = _
  have hp : adjacent45ForwardHom c i (a45P4 c i) =
      a45Coeff5 c i (headFactor c i 3) * a45P5 c i := (actual_adjacent45_coordinates c i).1
  have hu : a45P5 c i * a45Inv5 c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i)
  have htop : PrimeSpectrum.basicOpen (a45P5 c i) = ⊤ := by
    apply top_unique
    calc
      ⊤ = PrimeSpectrum.basicOpen (1 : FifthPreviousOpen c i) :=
        PrimeSpectrum.basicOpen_one.symm
      _ = PrimeSpectrum.basicOpen (a45P5 c i) ⊓ PrimeSpectrum.basicOpen (a45Inv5 c i) := by
        rw [← PrimeSpectrum.basicOpen_mul, hu]
      _ ≤ _ := inf_le_left
  rw [PrimeSpectrum.comap_basicOpen, hp, PrimeSpectrum.basicOpen_mul, htop, inf_top_eq]

#print axioms actual_a45_middle_restriction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
