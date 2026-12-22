import HROriginalKMClosedFibreFiniteChartIntersections

/-! The actual finite intersections of the six closed-fibre opens
are literal principal affine opens in a chart of the intersection.
This is the range assertion inside the actual closed-fibre scheme,
not merely inside a chosen test affine. -/
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMPrincipalRingScheme HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedFinLiftRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)

def publishedClosedFiniteIntersectionDen (a : Option (Fin 5)) (I : Finset (Option (Fin 5))) :
    originalSixFieldWhole K c i hi (residue c) a :=
  ∏ b ∈ I, originalSixFieldPairFstDen K c i hi (residue c) a b

def publishedClosedFiniteIntersectionIncl (a : Option (Fin 5)) (I : Finset (Option (Fin 5))) :
    Spec (CommRingCat.of (Localization.Away (publishedClosedFiniteIntersectionDen K c i hi a I))) ⟶
      publishedCompletedFieldFibre K c i hi (residue c) :=
  exactPrincipalSpec (publishedClosedFiniteIntersectionDen K c i hi a I) ≫
    publishedCompletedNamedFibreChartIncl K c i hi (residue c) a

theorem publishedClosedFiniteIntersectionIncl_open (a : Option (Fin 5)) (I : Finset (Option (Fin 5))) :
    IsOpenImmersion (publishedClosedFiniteIntersectionIncl K c i hi a I) := by
  letI : IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :=
    publishedCompletedNamedFibreChart_open K c i hi (residue c) a
  letI : IsOpenImmersion (exactPrincipalSpec (publishedClosedFiniteIntersectionDen K c i hi a I)) :=
    exactPrincipalSpec_open _
  unfold publishedClosedFiniteIntersectionIncl
  infer_instance

theorem publishedClosedFiniteIntersectionIncl_range (a : Option (Fin 5)) (I : Finset (Option (Fin 5)))
    (ha : a ∈ I) :
    Set.range (publishedClosedFiniteIntersectionIncl K c i hi a I).base =
      {x | ∀ b ∈ I, x ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base} := by
  let A := originalSixFieldWhole K c i hi (residue c) a
  letI : CommRing A := actualClosedFinLiftRing K c i hi a
  let f : A →+* A := RingHom.id A
  let j := publishedCompletedNamedFibreChartIncl K c i hi (residue c) a
  let e := exactPrincipalSpec (publishedClosedFiniteIntersectionDen K c i hi a I)
  have hf : exactSpecMap f ≫ j = j := by
    change Spec.map (CommRingCat.ofHom (RingHom.id A)) ≫ j = j
    simp
  have H := publishedCompletedClosedChart_finite_test_range K c i hi a I f
  change Set.range e.base =
    {y : PrimeSpectrum A | ∀ b ∈ I, y ∈ (exactSpecMap f ≫ j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base} at H
  rw [hf] at H
  change Set.range (e ≫ j).base = _
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    have hy : e.base y ∈ Set.range e.base := ⟨y,rfl⟩
    rw [H] at hy
    exact hy
  · intro hx
    have h₀ : x ∈ Set.range j.base := hx a ha
    obtain ⟨y,rfl⟩ := h₀
    have h₁ : y ∈ Set.range e.base := by
      rw [H]
      exact hx
    obtain ⟨z,hz⟩ := h₁
    exact ⟨z, congrArg (fun w => j.base w) hz⟩

#print axioms publishedClosedFiniteIntersectionIncl_open
#print axioms publishedClosedFiniteIntersectionIncl_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
