import D5ActualSpecOverlapPrincipalPreimage
import D5ActualSpecMapPrincipalRange
import D5ActualOriginalFirstOrderedAtlas
import HROriginalKMSixChartActualPrincipalRings

/-! The actual six original K–M charts form a principal-pair cover.
This consumes the old/sixth boundary point maps already proved to
come from their actual pullback, not coincident affine coordinates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalSixPair_preimage (a b : Fin 6) :
    originalSixChartOpen K (nativeD5SixChartIndex a) ⁻¹ᵁ nativeD5OriginalSixOrderedAtlas K b =
      PrimeSpectrum.basicOpen
        (originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)) := by
  let i := nativeD5SixChartIndex a
  let j := nativeD5SixChartIndex b
  letI := nativeD5OriginalSixChartOpen K j
  exact nativeActualSpecOverlap_preimage_eq_principal
    (originalSixChartOpen K i) (originalSixChartOpen K j)
    (Spec.map (originalSixPairFstRing K i j)) (Spec.map (originalSixPairSndRing K i j))
    (originalSixPairRing_native_pullback K i j) (originalSixPairFstDen K i j)
    (nativeActualSpecMap_principalRange (originalSixPairFstRing K i j) (originalSixPairFstDen K i j)
      (originalSixPairFstPrincipalEquiv K i j)
      (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K i j)))

#print axioms nativeD5OriginalSixPair_preimage
end HigherReconstruction.D5ActualAffine
end
