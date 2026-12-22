import HROriginalKMClosedFibreCechActualPairTest
import HROriginalKMClosedVChainBranchCartesian
import HROriginalKMClosedFifthAnchoredLaurentCech

/-! Restrictions of genuine original one-cochains to the four
chain components. The only nonempty pair on each component is its
true two-half overlap, with its original Laurent coordinate. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
open HROriginalKMAffineSpecRead
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

private theorem chainCech_idx_order : j.castSucc < j.succ := by
  change j.val < j.val+1
  omega

theorem closedVChainNativeCech_test_agrees :
    (lineLeft K ≫ closedVChainBranchLeftMap K c i hi j) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc) =
      (lineRight K ≫ closedVChainBranchRightMap K c i hi j) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ) := by
  rw [←closedVChainBranchCommonMap_fst, ←closedVChainBranchCommonMap_snd,
    Category.assoc, Category.assoc,
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some j.castSucc) (some j.succ)).w]

theorem closedVChainNativeCech_test_pair :
    publishedClosedFibrePairTest K c i hi (lineLeft K ≫ closedVChainBranchLeftMap K c i hi j)
      (lineRight K ≫ closedVChainBranchRightMap K c i hi j) (closedVChainNativeCech_test_agrees K c i hi j) =
      closedVChainBranchCommonMap K c i hi j := by
  apply (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some j.castSucc) (some j.succ)).hom_ext
  · rw [publishedClosedFibrePairTest_fst, closedVChainBranchCommonMap_fst]
  · rw [publishedClosedFibrePairTest_snd, closedVChainBranchCommonMap_snd]

def closedVChainNativeCech_positive (z : ActualClosedFibreCechOne K c i hi) : ClosedVReferenceTorus K :=
  closedVChainPairTorus K c i hi j (z.vv j.castSucc j.succ (chainCech_idx_order j))

theorem closedVChainNativeCech_exact (z : ActualClosedFibreCechOne K c i hi) :
    ∃ L R : Polynomial K, closedVReferenceNegative K R - closedVReferenceRead K L =
      closedVChainNativeCech_positive K c i hi j z := by
  obtain ⟨L,R,h⟩ := closedVReferenceCechDifference_surjective K (-closedVChainNativeCech_positive K c i hi j z)
  refine ⟨L,R,?_⟩
  have h' : -(closedVReferenceRead K L-closedVReferenceNegative K R) =
      -(-closedVChainNativeCech_positive K c i hi j z) :=
    congrArg (fun t : ClosedVReferenceTorus K => -t) h
  rwa [neg_sub, neg_neg] at h'

#print axioms closedVChainNativeCech_test_pair
#print axioms closedVChainNativeCech_exact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
