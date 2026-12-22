import D5ActualIndependentOldPrincipalPairs
import D5ActualAtlasFinitePrincipalIntersections
import D5ActualSpecOpenPresentation

/-! A concrete affine presentation of any nonempty finite
intersection of the exact old ordered atlas, obtained by a
single principal localization in an original chart belonging
to the index set. This supplies the source affine chart data
before the actual time or Cartan cuts; not a separatedness axiom. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixChartActualPrincipalRings
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5IndependentOldFiniteSpec (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualSpecOpenPresentation (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  let a : Fin 6 := hs.choose
  have ha : a ∈ s := hs.choose_spec
  let A := originalSixChartRing K (nativeD5SixChartIndex a)
  let j : Spec A ⟶ independentOldRawScheme K := independentOldWireSixIncl K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  let U := nativeD5IndependentOldOrderedAtlas K
  let d (b : Fin 6) : A := originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)
  have hU : nativeAtlasFiniteIntersection U s ≤ j.opensRange := nativeAtlasFiniteIntersection_le U ha
  have p : j ⁻¹ᵁ nativeAtlasFiniteIntersection U s = PrimeSpectrum.basicOpen (∏ b ∈ s, d b) :=
    nativeAtlasFiniteIntersection_preimage_eq_principal j U s d (fun b _ =>
      nativeD5IndependentOldOrderedPair_principal K a b)
  exact nativeActualSpecOpenPresentation_of_principal_preimage j (nativeAtlasFiniteIntersection U s) hU _ p

#print axioms nativeD5IndependentOldFiniteSpec
end HigherReconstruction.D5ActualAffine
end
