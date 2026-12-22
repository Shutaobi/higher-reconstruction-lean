import HROriginalKMClosedFirstRatioTorusLocalClosed
import HROriginalKMClosedCanonicalPullbackTransport

/-! Global closed immersion of the fifth actual P¹, obtained
from its six calculated original Cartesian restrictions. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance fifthActualFibreChartOpen_forComponent (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) a

private theorem closedFifthCanonicalLocalClosed (a : Option (Fin 5)) :
    Topology.IsClosedEmbedding
      (pullback.snd (closedFirstRatioComponentToActualFibre K c i hi)
        (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)).base ∧
      ∀ x, Function.Surjective
        ((pullback.snd (closedFirstRatioComponentToActualFibre K c i hi)
          (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)).stalkMap x).hom := by
  cases a with
  | none =>
    exact canonicalPullback_closed_read (closedFirstRatioWhole_sixth_cartesian K c i hi)
      (closedFirstRatioSixthNativeClosed K c i hi)
  | some r =>
    by_cases h₂ : r = 2
    · subst r
      exact canonicalPullback_closed_read (closedFirstRatioWhole_VTwo_cartesian K c i hi)
        (closedFirstRatioVTwoNativeClosed K c i hi)
    · by_cases h₃ : r = 3
      · subst r
        exact canonicalPullback_closed_read (closedFirstRatioWhole_VThree_cartesian K c i hi)
          (closedFirstRatioVThree_nativeClosed K c i hi)
      · have hr : r=0 ∨ r=1 ∨ r=4 := by fin_cases r <;> simp_all
        exact canonicalPullback_closed_read (closedFirstRatioWhole_torus_cartesian K c i hi r hr)
          (closedFirstRatioTorusMap_nativeClosed K c i hi r hr)

theorem closedFirstRatioComponent_globallyClosed :
    Topology.IsClosedEmbedding (closedFirstRatioComponentToActualFibre K c i hi).base :=
  (canonicalClosedCoverData (publishedCompletedNamedFibreCover K c i hi (residue c))
    (closedFirstRatioComponentToActualFibre K c i hi)).global_closed
      (fun a => (closedFifthCanonicalLocalClosed K c i hi a).1)

theorem closedFirstRatioComponent_globalStalkSurjective (x : markedP1 K) :
    Function.Surjective ((closedFirstRatioComponentToActualFibre K c i hi).stalkMap x).hom :=
  (canonicalClosedCoverData (publishedCompletedNamedFibreCover K c i hi (residue c))
    (closedFirstRatioComponentToActualFibre K c i hi)).global_stalk_surj
      (fun a => (closedFifthCanonicalLocalClosed K c i hi a).2) x

#print axioms closedFirstRatioComponent_globallyClosed
#print axioms closedFirstRatioComponent_globalStalkSurjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
