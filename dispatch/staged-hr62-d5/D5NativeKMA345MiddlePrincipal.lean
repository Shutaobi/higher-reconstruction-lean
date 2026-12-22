import D5GeoKMAdjacent34ResidualOverlap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
The original fourth pivot's middle principal open, independently of
the A45 and A345 candidates. The denominator is p₄q₄ = ℓ₄, not P_v.

This is an affine assertion inside Spec(A₄), not a global resolution
identification. For the actual completed resolution X one still needs
its affine opens Uᵢ, proofs hᵢ : IsAffineOpen Uᵢ, and coordinate
identifications eᵢ : Γ(X,Uᵢ) ≅ CommRingCat.of Aᵢ on the original graph
charts. Then the actual embedding is Spec.map eᵢ.hom ≫ hᵢ.fromSpec,
with range Uᵢ by hᵢ.opensRange_fromSpec and opensRange_comp_of_isIso.
On the actual affine intersection W, verify the square of eᵢ and eW
against X.presheaf.map (homOfLE (W ≤ Uᵢ)).op and the actual ratio map.
IsAffineOpen.map_fromSpec then proves the same-X scheme square. This
source neither posits those inputs nor assesses the manuscript's proof.
-/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

theorem actual_a345_middle_principal :
    ((Spec.map (CommRingCat.ofHom
      (algebraMap (FourthPivot c i)
        (Localization.Away (fourthPivotP c i * fourthPivotQ c i))))).opensRange =
      PrimeSpectrum.basicOpen (fourthPivotP c i) ⊓
        PrimeSpectrum.basicOpen (fourthPivotQ c i)) ∧
    (PrimeSpectrum.basicOpen (fourthPivotP c i) ⊓
      PrimeSpectrum.basicOpen (fourthPivotQ c i) =
        PrimeSpectrum.basicOpen (fourthPivotScalar c i (headFactor c i 3))) := by
  have hpq : fourthPivotP c i * fourthPivotQ c i =
      fourthPivotScalar c i (headFactor c i 3) := by
    apply sub_eq_zero.mp
    change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
      fourthPivotMk c i (MvPolynomial.C (headFactor c i 3)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hm := PrimeSpectrum.basicOpen_mul (fourthPivotP c i) (fourthPivotQ c i)
  constructor
  · apply TopologicalSpace.Opens.ext
    change Set.range (PrimeSpectrum.comap (algebraMap (FourthPivot c i)
        (Localization.Away (fourthPivotP c i * fourthPivotQ c i)))) =
      ((PrimeSpectrum.basicOpen (fourthPivotP c i) ⊓
        PrimeSpectrum.basicOpen (fourthPivotQ c i)) : Set (PrimeSpectrum (FourthPivot c i)))
    rw [← hm]
    exact PrimeSpectrum.localization_away_comap_range
      (Localization.Away (fourthPivotP c i * fourthPivotQ c i)) (fourthPivotP c i * fourthPivotQ c i)
  · rw [← hm, hpq]

#print axioms actual_a345_middle_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
