import HROriginalKMClosedNativePairFieldCover
import HROriginalKMClosedNativeRemainderChainFieldTest
import HROriginalKMClosedNativeRemainderFifthFieldTest

/-! All field tests of the same genuine Čech pairs detect the
normalized remainder, by the four original chain components
and the original fifth component, with no reduced surrogate. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
open HROriginalKMSixArcPairPrincipal HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualRemainderFieldPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

private theorem actualComponentIndex_cases (j : Fin 5) :
    (∃ k : Fin 4, j = k.castSucc) ∨ j = 4 := by
  by_cases h : j.val < 4
  · exact Or.inl ⟨⟨j.val,h⟩,Fin.ext rfl⟩
  · apply Or.inr
    apply Fin.ext
    have hj := j.isLt
    change j.val = 4
    omega

theorem closedNativeActualRemainder_vv_field (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    {F : Type u} [Field F] (a b : Fin 5) (hab : a<b)
    (m : originalSixFieldPair K c i hi (residue c) (some a) (some b) →+* F) :
    m ((closedNativeActualRemainder K c i hi z w.sections).vv a b hab) = 0 := by
  obtain ⟨j,t,ht⟩ := publishedClosedFibrePair_fieldReadsThroughMarkedComponent K c i hi (some a) (some b) m
  rcases actualComponentIndex_cases j with ⟨k,hk⟩ | h₄
  · rw [hk,closedVActualComponent_chain K c i hi k] at ht
    exact closedNativeActualRemainder_chain_field_vv K c i hi z n w k a b hab m t ht
  · rw [h₄,closedVActualComponent_firstRatio K c i hi] at ht
    exact closedNativeActualRemainder_fifth_field_vv K c i hi z n w a b hab m t ht

theorem closedNativeActualRemainder_sixth_field (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    {F : Type u} [Field F] (a : Fin 5)
    (m : originalSixFieldPair K c i hi (residue c) (some a) none →+* F) :
    m ((closedNativeActualRemainder K c i hi z w.sections).sixth a) = 0 := by
  obtain ⟨j,t,ht⟩ := publishedClosedFibrePair_fieldReadsThroughMarkedComponent K c i hi (some a) none m
  rcases actualComponentIndex_cases j with ⟨k,hk⟩ | h₄
  · rw [hk,closedVActualComponent_chain K c i hi k] at ht
    exact (closedNativeActualRemainder_chain_field_sixth_impossible K c i hi k a m t ht).elim
  · rw [h₄,closedVActualComponent_firstRatio K c i hi] at ht
    exact closedNativeActualRemainder_fifth_field_sixth K c i hi z n w a m t ht

#print axioms closedNativeActualRemainder_vv_field
#print axioms closedNativeActualRemainder_sixth_field
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
