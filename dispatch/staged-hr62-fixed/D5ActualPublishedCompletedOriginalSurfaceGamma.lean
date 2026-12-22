import HROriginalKMPublishedIndependentCompleted
import D5ActualContractionGammaHomNaturality

/-! The scalar on the completed independent graph is the scalar of
the same affine-arc Surface, read by its actual contraction and actual
adic arrow. No identification of global sections by finiteness is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5PublishedCompletedOriginalSurfaceGamma :
    Surface c →+* chartRing (⊤ : (publishedIndependentCompleted K c i hi).Opens) :=
  (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)).comp (morphism c)

theorem nativeD5PublishedCompletedOriginalSurfaceGamma_from_actual_arc (z : Surface c) :
    (publishedIndependentCompletedToArc K c i hi).appTop.hom
        (nativeActualContractionGammaHom (publishedIndependentArcContraction K c i hi) z) =
      nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi z :=
  nativeActualContractionGammaHom_natural
    (publishedIndependentArcContraction K c i hi) (publishedIndependentCompletedContraction K c i hi)
    (publishedIndependentCompletedToArc K c i hi) (CommRingCat.ofHom (morphism c))
    (publishedIndependentCompleted_isPullback K c i hi).w z

#print axioms nativeD5PublishedCompletedOriginalSurfaceGamma
#print axioms nativeD5PublishedCompletedOriginalSurfaceGamma_from_actual_arc
end HigherReconstruction.D5ActualAffine
end
