import D5ActualThreeAtlasFiniteFacesAffine
import D5ActualSpecOpenPresentation

/-! The original native W_s is presented by the literal product of
the old pair denominators in an original chart indexed by s. The
chosen Spec map lands in the same original six scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalFiniteFaceSpecPresentation (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualSpecOpenPresentation (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) := by
  let a : Fin 6 := hs.choose
  have ha : a ∈ s := hs.choose_spec
  let b := nativeD5SixChartIndex a
  let A := originalSixChartRing K b
  let j : Spec A ⟶ literalSixChartScheme K := originalSixChartOpen K b
  letI : IsOpenImmersion j := nativeD5OriginalSixChartOpen K b
  let U := nativeD5OriginalSixOrderedAtlas K
  let d (x : Fin 6) : A := originalSixPairFstDen K b (nativeD5SixChartIndex x)
  have sub : nativeAtlasFiniteIntersection U s ≤ j.opensRange := nativeAtlasFiniteIntersection_le U ha
  have pre : j ⁻¹ᵁ nativeAtlasFiniteIntersection U s = PrimeSpectrum.basicOpen (∏ x ∈ s, d x) :=
    nativeAtlasFiniteIntersection_preimage_eq_principal j U s d
      (fun x _ => nativeD5OriginalSixPair_preimage K a x)
  exact nativeActualSpecOpenPresentation_of_principal_preimage j (nativeAtlasFiniteIntersection U s) sub _ pre

theorem nativeD5OriginalFiniteFaceSpecPresentation_opensRange (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let P := nativeD5OriginalFiniteFaceSpecPresentation K s hs
    letI : IsOpenImmersion P.incl := P.isOpen
    P.incl.opensRange = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s := by
  let P := nativeD5OriginalFiniteFaceSpecPresentation K s hs
  letI : IsOpenImmersion P.incl := P.isOpen
  change P.incl.opensRange = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  apply TopologicalSpace.Opens.ext
  exact P.range

#print axioms nativeD5OriginalFiniteFaceSpecPresentation
#print axioms nativeD5OriginalFiniteFaceSpecPresentation_opensRange
end HigherReconstruction.D5ActualAffine
end
