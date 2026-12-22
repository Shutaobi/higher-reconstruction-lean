import HROriginalKMClosedVChainBranchRightOverlap
import HROriginalKMClosedFieldOrdinaryLineCompare
import HROriginalKMPublishedCompletedNamedFibrePair

/-! Four actual component morphisms from the marked reciprocal P¹
into the same original maximal-ideal closed fibre. Each gluing uses
the independent old first and second projections in the true pair. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme HROriginalPublishedNamedFibre
open HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

def closedVChainBranchLeftMap :
    lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some j.castSucc) :=
  exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi j))

def closedVChainBranchRightMap :
    lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some j.succ) :=
  exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualRightBranch K c i hi j))

def closedVChainBranchCommonMap :
    lineCommon K ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some j.castSucc) (some j.succ) :=
  exactSpecMap ((closedOrdinaryLaurentToLine K).comp (closedVChainPairTorus K c i hi j))

theorem closedVChainBranchCommonMap_fst :
    closedVChainBranchCommonMap K c i hi j ≫
      publishedCompletedNamedFibrePairFst K c i hi (residue c) (some j.castSucc) (some j.succ) =
    lineLeft K ≫ closedVChainBranchLeftMap K c i hi j := by
  change exactSpecMap ((closedOrdinaryLaurentToLine K).comp (closedVChainPairTorus K c i hi j)) ≫
      exactSpecMap (closedVAdjFst K c i hi j) =
    exactSpecMap (lineCommonRead K) ≫
      exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi j))
  rw [exactSpecMap, exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change closedOrdinaryLaurentToLine K (closedVChainPairTorus K c i hi j (closedVAdjFst K c i hi j a)) =
    lineCommonRead K (closedOrdinaryPolynomialToLine K (closedVActualLeftBranch K c i hi j a))
  rw [closedVChainPairTorus_fst]
  exact DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) _

theorem closedVChainBranchCommonMap_snd :
    closedVChainBranchCommonMap K c i hi j ≫
      publishedCompletedNamedFibrePairSnd K c i hi (residue c) (some j.castSucc) (some j.succ) =
    lineRight K ≫ closedVChainBranchRightMap K c i hi j := by
  change exactSpecMap ((closedOrdinaryLaurentToLine K).comp (closedVChainPairTorus K c i hi j)) ≫
      exactSpecMap (closedVAdjSnd K c i hi j) =
    exactSpecMap (lineOtherRead K) ≫
      exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualRightBranch K c i hi j))
  rw [exactSpecMap, exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change closedOrdinaryLaurentToLine K (closedVChainPairTorus K c i hi j (closedVAdjSnd K c i hi j a)) =
    lineOtherRead K (closedOrdinaryPolynomialToLine K (closedVActualRightBranch K c i hi j a))
  rw [closedVChainPairTorus_snd]
  exact DFunLike.congr_fun (closedOrdinaryLaurentToLine_neg K) _

private theorem closedVChainBranch_agrees :
    lineLeft K ≫ (closedVChainBranchLeftMap K c i hi j ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)) =
    lineRight K ≫ (closedVChainBranchRightMap K c i hi j ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)) := by
  rw [← Category.assoc, ← Category.assoc, ← closedVChainBranchCommonMap_fst, ← closedVChainBranchCommonMap_snd,
    Category.assoc, Category.assoc,
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some j.castSucc) (some j.succ)).w]

def closedVChainBranchToActualFibre : markedP1 K ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  descend (lineLeft K) (lineRight K)
    (closedVChainBranchLeftMap K c i hi j ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc))
    (closedVChainBranchRightMap K c i hi j ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ))
    (closedVChainBranch_agrees K c i hi j)

theorem closedVChainBranchToActualFibre_left :
    lineInclude K false ≫ closedVChainBranchToActualFibre K c i hi j =
      closedVChainBranchLeftMap K c i hi j ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc) :=
  descend_left _ _ _ _ _

theorem closedVChainBranchToActualFibre_right :
    lineInclude K true ≫ closedVChainBranchToActualFibre K c i hi j =
      closedVChainBranchRightMap K c i hi j ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ) :=
  descend_right _ _ _ _ _

#print axioms closedVChainBranchCommonMap_fst
#print axioms closedVChainBranchCommonMap_snd
#print axioms closedVChainBranchToActualFibre_left
#print axioms closedVChainBranchToActualFibre_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
