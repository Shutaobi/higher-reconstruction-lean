import HROriginalKMPublishedCompletedGraphIntoAmbient

/-! The independent old closed graph, pulled back along the actual
finished ambient base change. This pullback carrier is defined from
the old graph and the ambient arrows; existence is witnessed by the
verified geometric square. Both of the canonical maps
from the adopted finished graph are fixed by the actual square. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalPublishedIndependentCompleted HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedCompletedOverPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance completedAmbientIndependentOldGraph_hasPullback :
    HasPullback (completedOriginalAmbientToOld K c i hi) (independentOldRawInAmbient K) :=
  (publishedCompletedIntoAmbient_isPullback K c i hi).hasPullback

abbrev PublishedCompletedPulledOldGraph : Scheme.{u} :=
  pullback (completedOriginalAmbientToOld K c i hi) (independentOldRawInAmbient K)

def publishedCompletedPulledOldGraphToAmbient :
    PublishedCompletedPulledOldGraph K c i hi ⟶ completedOriginalAmbient K c i hi :=
  pullback.fst (completedOriginalAmbientToOld K c i hi) (independentOldRawInAmbient K)

def publishedCompletedPulledOldGraphToOld :
    PublishedCompletedPulledOldGraph K c i hi ⟶ independentOldRawScheme K :=
  pullback.snd (completedOriginalAmbientToOld K c i hi) (independentOldRawInAmbient K)

def publishedCompletedPulledOldGraphIso :
    publishedIndependentCompleted K c i hi ≅ PublishedCompletedPulledOldGraph K c i hi :=
  (publishedCompletedIntoAmbient_isPullback K c i hi).isoPullback

theorem publishedCompletedPulledOldGraphIso_ambient :
    (publishedCompletedPulledOldGraphIso K c i hi).hom ≫ publishedCompletedPulledOldGraphToAmbient K c i hi =
      publishedCompletedIntoAmbient K c i hi :=
  (publishedCompletedIntoAmbient_isPullback K c i hi).isoPullback_hom_fst

theorem publishedCompletedPulledOldGraphIso_old :
    (publishedCompletedPulledOldGraphIso K c i hi).hom ≫ publishedCompletedPulledOldGraphToOld K c i hi =
      publishedIndependentCompletedForgetToOld K c i hi :=
  (publishedCompletedIntoAmbient_isPullback K c i hi).isoPullback_hom_snd

theorem publishedCompletedPulledOldGraphIso_target :
    (publishedCompletedPulledOldGraphIso K c i hi).hom ≫ publishedCompletedPulledOldGraphToAmbient K c i hi ≫
      completedOriginalAmbientToBase K c i hi = publishedIndependentCompletedContraction K c i hi := by
  rw [← Category.assoc, publishedCompletedPulledOldGraphIso_ambient, publishedCompletedIntoAmbient_reads_target]

#print axioms publishedCompletedPulledOldGraphIso_ambient
#print axioms publishedCompletedPulledOldGraphIso_old
#print axioms publishedCompletedPulledOldGraphIso_target
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
