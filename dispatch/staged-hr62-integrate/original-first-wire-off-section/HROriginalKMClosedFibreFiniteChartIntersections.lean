import HROriginalKMClosedFibreChartInverseRange

/-! Every finite intersection of the original affine closed-fibre
cover, viewed inside any original affine chart, is its literal
principal open of the product of the actual pair denominators.
The stronger version holds after an arbitrary affine chart test. -/
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedClosedChart_finite_test_preimage {A : Type u} [CommRing A]
    (a : Option (Fin 5)) (I : Finset (Option (Fin 5)))
    (f : originalSixFieldWhole K c i hi (residue c) a →+* A) :
    {x : PrimeSpectrum A | ∀ b ∈ I, x ∈
      (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base} =
      (↑(PrimeSpectrum.basicOpen (∏ b ∈ I, f (originalSixFieldPairFstDen K c i hi (residue c) a b))) :
        Set (PrimeSpectrum A)) := by
  ext x
  let e : Option (Fin 5) → A := fun b => f (originalSixFieldPairFstDen K c i hi (residue c) a b)
  have h (b : Option (Fin 5)) :
      x ∈ (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base ↔ e b ∉ x.asIdeal := by
    rw [publishedCompletedClosedChart_test_preimage K c i hi a b f]
    rfl
  change (∀ b ∈ I, x ∈ (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base) ↔
    (∏ b ∈ I, e b) ∉ x.asIdeal
  haveI : x.asIdeal.IsPrime := x.isPrime
  have hp : (∏ b ∈ I, e b) ∈ x.asIdeal ↔ ∃ b ∈ I, e b ∈ x.asIdeal := Ideal.IsPrime.prod_mem_iff
  constructor
  · intro hx hb
    obtain ⟨b,hb,hp'⟩ := hp.mp hb
    exact (h b).mp (hx b hb) hp'
  · intro hx b hb
    exact (h b).mpr (fun he => hx (hp.mpr ⟨b,hb,he⟩))

theorem publishedCompletedClosedChart_finite_test_range {A : Type u} [CommRing A]
    (a : Option (Fin 5)) (I : Finset (Option (Fin 5)))
    (f : originalSixFieldWhole K c i hi (residue c) a →+* A) :
    Set.range (exactPrincipalSpec (∏ b ∈ I, f (originalSixFieldPairFstDen K c i hi (residue c) a b))).base =
    {x : PrimeSpectrum A | ∀ b ∈ I, x ∈
      (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base} := by
  rw [publishedCompletedClosedChart_finite_test_preimage K c i hi a I f, exactPrincipalSpec_range]

#print axioms publishedCompletedClosedChart_finite_test_preimage
#print axioms publishedCompletedClosedChart_finite_test_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
