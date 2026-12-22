import HROriginalKMClosedNormalizationCechOffsets
import HROriginalKMClosedChainNativeCechExact
import HROriginalKMClosedFifthNativeCechExact
import HROriginalKMClosedTranslatedNodeNativeCech

/-! For an original affine-tested closed-fibre cocycle, solve its
Čech restrictions on all five normalization components at once.
The same node compatibility conditions as the actual six reduced
chart section rings are satisfied. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

structure ClosedNativeNormalizationCechSolution (z : ActualClosedFibreCechOne K c i hi) : Type u where
  sections : ClosedNativeNormalizationZero K
  chain : ∀ j : Fin 4,
    closedVReferenceNegative K (sections.R j) - closedVReferenceRead K (sections.L j) =
      closedVChainNativeCech_positive K c i hi j z
  rightPair : sections.fifthThree - sections.fifthTwo =
    closedVTranslatedOverlapRead K c i hi (z.vv 2 3 (by decide))
  torus₂ : sections.fifthTorus 2 = closedVReferenceNegative K sections.fifthTwo
  torus₃ : sections.fifthTorus 3 = closedVReferenceNegative K sections.fifthThree
  fifthVV : ∀ r t (h : r<t), sections.fifthTorus t - sections.fifthTorus r =
    fifthClosedTorusPairRead K c i hi (some r) (some t) (z.vv r t h)
  fifthSixth : ∀ r, closedVReferenceRead K sections.fifthLeft - sections.fifthTorus r =
    fifthClosedTorusPairRead K c i hi (some r) none (z.sixth r)
  nodes : ∀ j, closedNativeNormalizationNodeDefect K sections j = 0
  repeatedNode : closedNativeNormalizationVThreeDefect K sections = 0

theorem closedNativeNormalizationCech_solve (z : ActualClosedFibreCechOne K c i hi)
    (hz : PublishedClosedFibreAffineCocycle K c i hi z) :
    Nonempty (ClosedNativeNormalizationCechSolution K c i hi z) := by
  classical
  have hC (j : Fin 4) := closedVChainNativeCech_exact K c i hi j z
  choose L R hC using hC
  obtain ⟨LF,R₂,R₃,T,h₂,h₃,hRR,hVV,hSixth⟩ := fifthNativeRestrictedCech_exact K c i hi z hz
  let s : ClosedNativeNormalizationZero K := ⟨L,R,LF,R₂,R₃,T⟩
  have hn : closedNativeNormalizationVThreeDefect K s = closedNativeNormalizationNodeDefect K s 3 := by
    change closedVPointValue K 1 (R 2)-closedVPointValue K 0 R₃ =
      closedVPointValue K 1 (L 2)-closedVPointValue K 0 R₂
    have hC' : closedVReferenceNegative K (R 2)-closedVReferenceRead K (L 2) =
        closedVChainPairTorus K c i hi (2 : Fin 4) (z.vv 2 3 (by decide)) := hC 2
    exact (actualTranslatedNode_mismatch_agrees K c i hi (z.vv 2 3 (by decide)) (L 2) (R 2) R₂ R₃ hC' hRR).symm
  obtain ⟨δ,hN,hN₃⟩ := closedNativeNormalizationNodes_adjust K s hn
  let w := closedNativeNormalizationShift K s δ
  refine ⟨⟨w,?_,?_,?_,?_,?_,?_,hN,hN₃⟩⟩
  · intro j
    change closedVReferenceNegative K (R j+Polynomial.C (δ j.castSucc)) -
      closedVReferenceRead K (L j+Polynomial.C (δ j.castSucc)) = _
    rw [map_add,map_add,closedVReferenceNegative_C]
    exact (add_sub_add_right_eq_sub _ _ _).trans (hC j)
  · change (R₃+Polynomial.C (δ 4))-(R₂+Polynomial.C (δ 4)) = _
    exact (add_sub_add_right_eq_sub _ _ _).trans hRR
  · change T 2+closedVReferenceRead K (Polynomial.C (δ 4)) =
      closedVReferenceNegative K (R₂+Polynomial.C (δ 4))
    rw [map_add,closedVReferenceNegative_C,h₂]
  · change T 3+closedVReferenceRead K (Polynomial.C (δ 4)) =
      closedVReferenceNegative K (R₃+Polynomial.C (δ 4))
    rw [map_add,closedVReferenceNegative_C,h₃]
  · intro r t h
    change (T t+closedVReferenceRead K (Polynomial.C (δ 4))) -
      (T r+closedVReferenceRead K (Polynomial.C (δ 4))) = _
    exact (add_sub_add_right_eq_sub _ _ _).trans (hVV r t h)
  · intro r
    change closedVReferenceRead K (LF+Polynomial.C (δ 4)) -
      (T r+closedVReferenceRead K (Polynomial.C (δ 4))) = _
    rw [map_add]
    exact (add_sub_add_right_eq_sub _ _ _).trans (hSixth r)

#print axioms closedNativeNormalizationCech_solve
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
