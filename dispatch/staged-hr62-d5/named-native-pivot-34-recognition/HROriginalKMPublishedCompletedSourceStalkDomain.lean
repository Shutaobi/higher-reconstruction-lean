import HROriginalKMPublishedCompletedSourceRegular

/-! A separate, named elementary consequence for the actual original
completed source: every stalk is a domain by Stacks 00NP, since it
was proved regular in the sense of its genuine maximal ideal. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def RegularLocalDomain_00NP : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R], RegularLocalRingByDimension R → IsDomain R

end HigherReconstruction.D5Contact.HROriginalRegularitySemantics

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedSixAtlas
open HROriginalPublishedIndependentCompleted HROriginalKMArcSmoothCharts
open HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedIndependentCompleted_stalkDomain_of_namedInputs
    (disk : FormalDiskRegular_032C_0AFS.{u})
    (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (tag07PX : G_Ring_07PX.{u}) (tag0AH2 : RegularCompletion_0AH2.{u})
    (tag07C1 : RegularBaseChange_07C1.{u}) (tag0H7S : RegularAscends_0H7S.{u})
    (tag00NP : RegularLocalDomain_00NP.{u}) (x : publishedIndependentCompleted K c i hi) :
    IsDomain ((publishedIndependentCompleted K c i hi).presheaf.stalk x) := by
  letI := (publishedIndependentCompleted K c i hi).isLocalRing x
  exact tag00NP _ (publishedIndependentCompleted_regularAt_every_point K c i hi disk poly
    tag0316 tag07PX tag0AH2 tag07C1 tag0H7S x)

#print axioms publishedIndependentCompleted_stalkDomain_of_namedInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedSixAtlas
