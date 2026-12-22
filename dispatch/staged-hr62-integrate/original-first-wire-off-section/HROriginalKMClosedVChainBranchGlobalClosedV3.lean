import HROriginalKMClosedVChainBranchCartesian
import HROriginalKMClosedFibreActualBranchLocalClosed
import HROriginalKMClosedCanonicalPullbackTransport

/-! The four actual chain P¹ maps are globally closed with
surjective stalk maps in the original maximal-ideal fibre.
This uses all six true target opens, with the four unoccupied
ones proved empty on each component. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

local instance closedActualFibreChartOpen_forComponent (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) a

private theorem closedVChainCanonicalLocalClosed (a : Option (Fin 5)) :
    Topology.IsClosedEmbedding
      (pullback.snd (closedVChainBranchToActualFibre K c i hi j)
        (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)).base ∧
      ∀ x, Function.Surjective
        ((pullback.snd (closedVChainBranchToActualFibre K c i hi j)
          (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)).stalkMap x).hom := by
  by_cases hL : a = some j.castSucc
  · subst a
    exact canonicalPullback_closed_read (closedVChainBranch_left_cartesian K c i hi j)
      (closedVChainLeftNativeClosed K c i hi j)
  · by_cases hR : a = some j.succ
    · subst a
      exact canonicalPullback_closed_read (closedVChainBranch_right_cartesian K c i hi j)
        (closedVChainRightNativeClosed K c i hi j)
    · exact canonicalPullback_closed_empty _ _ (closedVChainBranch_other_inverseEmpty K c i hi j a hL hR)

theorem closedVChainBranch_globallyClosed :
    Topology.IsClosedEmbedding (closedVChainBranchToActualFibre K c i hi j).base :=
  (canonicalClosedCoverData (publishedCompletedNamedFibreCover K c i hi (residue c))
    (closedVChainBranchToActualFibre K c i hi j)).global_closed
      (fun a => (closedVChainCanonicalLocalClosed K c i hi j a).1)

theorem closedVChainBranch_globalStalkSurjective
    (x : HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1.markedP1 K) :
    Function.Surjective ((closedVChainBranchToActualFibre K c i hi j).stalkMap x).hom :=
  (canonicalClosedCoverData (publishedCompletedNamedFibreCover K c i hi (residue c))
    (closedVChainBranchToActualFibre K c i hi j)).global_stalk_surj
      (fun a => (closedVChainCanonicalLocalClosed K c i hi j a).2) x

#print axioms closedVChainBranch_globallyClosed
#print axioms closedVChainBranch_globalStalkSurjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
