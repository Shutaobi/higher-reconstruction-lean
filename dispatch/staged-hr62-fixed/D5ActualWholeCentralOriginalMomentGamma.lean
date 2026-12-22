import D5ActualOriginalKMExtendedMoment
import D5ActualWholeCentralToOriginalWireZero
import D5ActualContractionGammaHomNaturality

/-! The fixed original affine CBH moment coefficients vanish after
the true global structure-ring pullback to the actual whole central
surface. This is the whole t=0 surface, not its maximal-ideal fibre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut HROriginalKMOriginalCartanBase
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMMomentOnOldGamma (v : Option (Fin 5)) :
    chartRing (⊤ : (independentOldRawScheme K).Opens) :=
  nativeActualContractionGammaHom (independentOldRawWireProjection K)
    (originalBToSurface K (originalKMExtendedMoment K v))

theorem publishedWholeCentral_originalMomentGamma_zero (c i : K) (hi : i ^ 2 = -1) (v : Option (Fin 5)) :
    (publishedWholeCentralToOld K c i hi).appTop.hom (originalKMMomentOnOldGamma K v) = 0 := by
  have sq := (publishedWholeCentral_overWire_isPullback K c i hi).w
  rw [wholeCentralOriginalWireMap_reads_ring c i hi] at sq
  have natural := nativeActualContractionGammaHom_natural (independentOldRawWireProjection K)
    (publishedCompletedCentralSurface_toCentral K c i hi) (publishedWholeCentralToOld K c i hi)
    (CommRingCat.ofHom (originalWireToWholeCentral c i hi)) sq (originalBToSurface K (originalKMExtendedMoment K v))
  change (publishedWholeCentralToOld K c i hi).appTop.hom (originalKMMomentOnOldGamma K v) =
    nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)
      (originalWireToWholeCentral c i hi (originalBToSurface K (originalKMExtendedMoment K v))) at natural
  rw [originalKMExtendedMoment_reads_wholeCentral c i hi v, map_zero] at natural
  exact natural

#print axioms publishedWholeCentral_originalMomentGamma_zero
end HigherReconstruction.D5ActualAffine
end
