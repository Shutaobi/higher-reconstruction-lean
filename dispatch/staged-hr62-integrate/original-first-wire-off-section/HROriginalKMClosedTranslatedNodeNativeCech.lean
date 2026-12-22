import HROriginalKMClosedLineCommonAtOne
import HROriginalKMClosedFirstRatioVThreeScheme
import HROriginalKMClosedVChainBranchScheme
import HROriginalKMAffineSpecRead

/-! The translated node has one actual read on V₂∩V₃. The chain
P¹ reaches it via its Laurent torus point 1, while the fifth P¹
reaches it through its right affine origin. The two maps into
the original overlap agree, not just their images in a new model. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalPublishedNamedFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem actualTranslatedNodeSameVTwoChart :
    lineTestChart (RingHom.id K) 1 ≫ closedVChainBranchLeftMap K c i hi (2 : Fin 4) =
      lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioComponentRight K c i hi := by
  change exactSpecMap (lineRead (RingHom.id K) 1) ≫
      exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi 2)) =
    exactSpecMap (lineRead (RingHom.id K) 0) ≫
      exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc,
    closedOrdinaryLineTest_eval, closedVFirstRatioNodeRingRead]

theorem actualTranslatedNodeSameOriginalPair :
    nativeLineCommonAtOne K ≫ closedVChainBranchCommonMap K c i hi (2 : Fin 4) =
      lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioVTwoVThreeCommon K c i hi := by
  let u₀ := nativeLineCommonAtOne K ≫ closedVChainBranchCommonMap K c i hi (2 : Fin 4)
  let u₁ := lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioVTwoVThreeCommon K c i hi
  let π₂ := publishedCompletedNamedFibrePairFst K c i hi (residue c) (some 2) (some 3)
  let π₃ := publishedCompletedNamedFibrePairSnd K c i hi (residue c) (some 2) (some 3)
  let j₂ := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)
  let j₃ := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)
  let P := publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some 2) (some 3)
  have h₂ : u₀ ≫ π₂ = u₁ ≫ π₂ := by
    change (nativeLineCommonAtOne K ≫ closedVChainBranchCommonMap K c i hi (2 : Fin 4)) ≫
        publishedCompletedNamedFibrePairFst K c i hi (residue c) (some (2 : Fin 4).castSucc) (some (2 : Fin 4).succ) =
      (lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioVTwoVThreeCommon K c i hi) ≫
        publishedCompletedNamedFibrePairFst K c i hi (residue c) (some 2) (some 3)
    rw [Category.assoc, Category.assoc, closedVChainBranchCommonMap_fst,
      closedFirstRatioVTwoVThreeCommon_fst, ← Category.assoc, nativeLineCommonAtOne_left]
    exact actualTranslatedNodeSameVTwoChart K c i hi
  have hW : π₂ ≫ j₂ = π₃ ≫ j₃ := P.w
  have h₃ : u₀ ≫ π₃ = u₁ ≫ π₃ := by
    letI : IsOpenImmersion j₃ := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some 3)
    apply (cancel_mono j₃).mp
    simp only [Category.assoc, ← hW]
    simpa only [Category.assoc] using congrArg (fun t => t ≫ j₂) h₂
  exact P.hom_ext h₂ h₃

theorem actualTranslatedNodeSameOriginalPair_read
    (x : originalSixFieldPair K c i hi (residue c) (some 2) (some 3)) :
    closedLaurentAtOne K (closedVChainPairTorus K c i hi (2 : Fin 4) x) =
      closedVPointValue K 0 (closedVTranslatedOverlapRead K c i hi x) := by
  have h := congrArg (fun m : Spec (CommRingCat.of K) ⟶
      publishedCompletedNamedFibrePair K c i hi (residue c) (some 2) (some 3) =>
        (nativeSpecMapRead m).hom x) (actualTranslatedNodeSameOriginalPair K c i hi)
  change (nativeSpecMapRead (nativeLineCommonAtOne K ≫ closedVChainBranchCommonMap K c i hi (2 : Fin 4))).hom x =
    (nativeSpecMapRead (lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioVTwoVThreeCommon K c i hi)).hom x at h
  rw [nativeSpecMapRead_comp, nativeSpecMapRead_comp] at h
  change (nativeSpecMapRead (Spec.map (CommRingCat.ofHom
      ((closedOrdinaryLaurentToLine K).comp (closedVChainPairTorus K c i hi (2 : Fin 4))))) ≫
      nativeSpecMapRead (Spec.map (CommRingCat.ofHom (nativeLineCommonAtOneRead K)))).hom x =
    (nativeSpecMapRead (Spec.map (CommRingCat.ofHom
      ((closedOrdinaryPolynomialToLine K).comp (closedVTranslatedOverlapRead K c i hi)))) ≫
      nativeSpecMapRead (Spec.map (CommRingCat.ofHom (lineRead (RingHom.id K) 0)))).hom x at h
  simp only [nativeSpecMapRead_specMap] at h
  exact h.trans (DFunLike.congr_fun (closedOrdinaryLineTest_eval K 0) (closedVTranslatedOverlapRead K c i hi x))

theorem actualTranslatedNode_mismatch_agrees
    (x : originalSixFieldPair K c i hi (residue c) (some 2) (some 3))
    (L R V₂ V₃ : Polynomial K)
    (hChain : closedVReferenceNegative K R - closedVReferenceRead K L = closedVChainPairTorus K c i hi (2 : Fin 4) x)
    (hFifth : V₃-V₂ = closedVTranslatedOverlapRead K c i hi x) :
    closedVPointValue K 1 L - closedVPointValue K 0 V₂ =
      closedVPointValue K 1 R - closedVPointValue K 0 V₃ := by
  have hL : closedLaurentAtOne K (closedVReferenceNegative K R - closedVReferenceRead K L) =
      closedLaurentAtOne K (closedVChainPairTorus K c i hi (2 : Fin 4) x) :=
    congrArg (closedLaurentAtOne K) hChain
  have hR : closedVPointValue K 0 (V₃-V₂) = closedVPointValue K 0 (closedVTranslatedOverlapRead K c i hi x) :=
    congrArg (closedVPointValue K 0) hFifth
  rw [map_sub, closedLaurentAtOne_neg,closedLaurentAtOne_pos] at hL
  rw [map_sub] at hR
  have he := hL.trans ((actualTranslatedNodeSameOriginalPair_read K c i hi x).trans hR.symm)
  calc
    _ = (closedVPointValue K 1 R - closedVPointValue K 0 V₃) -
        ((closedVPointValue K 1 R - closedVPointValue K 1 L) -
          (closedVPointValue K 0 V₃ - closedVPointValue K 0 V₂)) := by abel
    _ = _ := by rw [he,sub_self,sub_zero]

#print axioms actualTranslatedNodeSameOriginalPair
#print axioms actualTranslatedNodeSameOriginalPair_read
#print axioms actualTranslatedNode_mismatch_agrees
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
