import HROriginalKMClosedFirstRatioCartesian
import HROriginalKMClosedFibreActualComponentIncidence
import HigherReconstruction.PaperJoins.Sec081ActualAdjacentChainOnlyLiteralNode

/-! No extra fifth-curve edges occur. Use the exact two inverse chart
ranges of each genuine chain P¹ and the actual fifth-component
inverse charts. In the separated charts one side is its actual
torus and the chain has an axis zero; in V₂,V₃ the parallel
translated axis is disjoint and the perpendicular one has a
unique intersection at the original fifth marked point. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedSixthMixedLaurent HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalActualFifthOnlyMeetsThirdChainAtLiteralNode81 (j : Fin 4)
    (z : publishedCompletedFieldFibre K c i hi (residue c))
    (hz₁ : z ∈ Set.range (closedVChainBranchToActualFibre K c i hi j).base)
    (hz₂ : z ∈ Set.range (closedFirstRatioComponentToActualFibre K c i hi).base) :
    j = 2 ∧ z = (closedVMarkedLinePoint K true 0 ≫
      closedFirstRatioComponentToActualFibre K c i hi).base
        (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  obtain ⟨p,hp⟩ := hz₁
  obtain ⟨q,hq⟩ := hz₂
  obtain ⟨a,w,hw⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) z
  have hJ : p ∈ (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base :=
    ⟨w,hw.trans hp.symm⟩
  have ha : a = some j.castSucc ∨ a = some j.succ := by
    by_contra hn
    push_neg at hn
    rw [closedVChainBranch_other_inverseEmpty K c i hi j a hn.1 hn.2] at hJ
    exact hJ
  rcases ha with hL | hR
  · subst a
    fin_cases j
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (0 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,_,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 0)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K false) (closedFirstRatioTorusIncl K)
        (closedVChainBranchLeftMap K c i hi 0) (closedFirstRatioTorusMap K c i hi 0)
        (closedVChainBranch_left_inverseRange K c i hi 0) (closedFirstRatioWhole_torus_inverseRange K c i hi 0 (Or.inl rfl))
        (closedVChainBranchToActualFibre_left K c i hi 0) (closedFirstRatioTorusInflate K c i hi 0)
        p q z hp hq ⟨w,hw⟩
      exact False.elim (originalActualZeroAxisDisjointFromFirstRatioTorus81 K c i hi 0 false (closedVLeftAxis_kills K 0) u v he)
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (1 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,_,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 1)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K false) (closedFirstRatioTorusIncl K)
        (closedVChainBranchLeftMap K c i hi 1) (closedFirstRatioTorusMap K c i hi 1)
        (closedVChainBranch_left_inverseRange K c i hi 1) (closedFirstRatioWhole_torus_inverseRange K c i hi 1 (Or.inr (Or.inl rfl)))
        (closedVChainBranchToActualFibre_left K c i hi 1) (closedFirstRatioTorusInflate K c i hi 1)
        p q z hp hq ⟨w,hw⟩
      exact False.elim (originalActualZeroAxisDisjointFromFirstRatioTorus81 K c i hi 1 false (closedVLeftAxis_kills K 1) u v he)
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (2 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,hv,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 2)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K false) (lineInclude K true)
        (closedVChainBranchLeftMap K c i hi 2) (closedFirstRatioComponentRight K c i hi)
        (closedVChainBranch_left_inverseRange K c i hi 2) (closedFirstRatioWhole_VTwo_inverseRange K c i hi)
        (closedVChainBranchToActualFibre_left K c i hi 2) (closedFirstRatioComponentToActualFibre_right K c i hi)
        p q z hp hq ⟨w,hw⟩
      have hnode := originalActualOppositeAxisPointReads81 K c i hi 2 false 0 1 (closedVLeftAxis_kills K 2) (closedVTranslatedTwo_kills K) u v he
      refine ⟨rfl,?_⟩
      rw [← hq, ← hv, hnode.2]
      simp only [closedVMarkedLinePoint,Scheme.comp_base_apply]
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (3 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,_,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 3)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K false) (lineInclude K true)
        (closedVChainBranchLeftMap K c i hi 3) (closedFirstRatioVThreeMap K c i hi)
        (closedVChainBranch_left_inverseRange K c i hi 3) (closedFirstRatioWhole_VThree_inverseRange K c i hi)
        (closedVChainBranchToActualFibre_left K c i hi 3) (closedFirstRatioComponentToActualFibre_VThree K c i hi)
        p q z hp hq ⟨w,hw⟩
      exact False.elim (originalActualParallelAxesDisjoint81 K c i hi 3 false 0 1 (closedVLeftAxis_kills K 3) (closedVTranslatedThree_kills K) zero_ne_one u v he)
  · subst a
    fin_cases j
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (1 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,_,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 0)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K true) (closedFirstRatioTorusIncl K)
        (closedVChainBranchRightMap K c i hi 0) (closedFirstRatioTorusMap K c i hi 1)
        (closedVChainBranch_right_inverseRange K c i hi 0) (closedFirstRatioWhole_torus_inverseRange K c i hi 1 (Or.inr (Or.inl rfl)))
        (closedVChainBranchToActualFibre_right K c i hi 0) (closedFirstRatioTorusInflate K c i hi 1)
        p q z hp hq ⟨w,hw⟩
      exact False.elim (originalActualZeroAxisDisjointFromFirstRatioTorus81 K c i hi 1 true (closedVRightAxis_kills K 0) u v he)
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (2 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,_,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 1)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K true) (lineInclude K true)
        (closedVChainBranchRightMap K c i hi 1) (closedFirstRatioComponentRight K c i hi)
        (closedVChainBranch_right_inverseRange K c i hi 1) (closedFirstRatioWhole_VTwo_inverseRange K c i hi)
        (closedVChainBranchToActualFibre_right K c i hi 1) (closedFirstRatioComponentToActualFibre_right K c i hi)
        p q z hp hq ⟨w,hw⟩
      exact False.elim (originalActualParallelAxesDisjoint81 K c i hi 2 true 0 1 (closedVRightAxis_kills K 1) (closedVTranslatedTwo_kills K) zero_ne_one u v he)
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (3 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,hv,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 2)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K true) (lineInclude K true)
        (closedVChainBranchRightMap K c i hi 2) (closedFirstRatioVThreeMap K c i hi)
        (closedVChainBranch_right_inverseRange K c i hi 2) (closedFirstRatioWhole_VThree_inverseRange K c i hi)
        (closedVChainBranchToActualFibre_right K c i hi 2) (closedFirstRatioComponentToActualFibre_VThree K c i hi)
        p q z hp hq ⟨w,hw⟩
      have hnode := originalActualOppositeAxisPointReads81 K c i hi 3 true 0 1 (closedVRightAxis_kills K 2) (closedVTranslatedThree_kills K) u v he
      refine ⟨rfl,?_⟩
      rw [← hq, ← hv, hnode.2]
      simp only [closedVMarkedLinePoint,Scheme.comp_base_apply]
    · let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (4 : Fin 5))
      letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
      obtain ⟨u,v,_,_,he⟩ := actualTwoOriginalChartPointLifts81
        (closedVChainBranchToActualFibre K c i hi 3)
        (closedFirstRatioComponentToActualFibre K c i hi) J
        (lineInclude K true) (closedFirstRatioTorusIncl K)
        (closedVChainBranchRightMap K c i hi 3) (closedFirstRatioTorusMap K c i hi 4)
        (closedVChainBranch_right_inverseRange K c i hi 3) (closedFirstRatioWhole_torus_inverseRange K c i hi 4 (Or.inr (Or.inr rfl)))
        (closedVChainBranchToActualFibre_right K c i hi 3) (closedFirstRatioTorusInflate K c i hi 4)
        p q z hp hq ⟨w,hw⟩
      exact False.elim (originalActualZeroAxisDisjointFromFirstRatioTorus81 K c i hi 4 true (closedVRightAxis_kills K 3) u v he)

#print axioms originalActualFifthOnlyMeetsThirdChainAtLiteralNode81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
