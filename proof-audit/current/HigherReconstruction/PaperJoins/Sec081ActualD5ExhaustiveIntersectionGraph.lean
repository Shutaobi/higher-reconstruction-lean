import HigherReconstruction.PaperJoins.Sec081ActualNonadjacentChainCurvesDisjoint
import HigherReconstruction.PaperJoins.Sec081ActualAdjacentChainOnlyLiteralNode
import HigherReconstruction.PaperJoins.Sec081ActualFifthOnlyThirdChainLiteralNode

/-! The precise original D5 intersection graph on the five already
closed marked P¹'s that cover the actual residue fibre. Every pair
of distinct components meets exactly when the original four-edge
tree includes it, and every common point is the literal existing
node. No nonedge or extra point is admitted. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedSixthMixedLaurent
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem originalActualD5OrderedIntersection81 (r s : Fin 5) (h : r.val < s.val)
    (z : publishedCompletedFieldFibre K c i hi (residue c))
    (hr : z ∈ Set.range (closedVActualComponent K c i hi r).base)
    (hs : z ∈ Set.range (closedVActualComponent K c i hi s).base) :
    ∃ j : Fin 4, closedVReducedTreeTail j = r ∧ closedVReducedTreeHead j = s ∧
      z = (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  fin_cases r <;> fin_cases s <;> norm_num at h
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (0 : Fin 4)).base at hr
    change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (1 : Fin 4)).base at hs
    refine ⟨0,rfl,rfl,?_⟩
    change z = (closedVMarkedLinePoint K true 0 ≫
      closedVChainBranchToActualFibre K c i hi (0 : Fin 4)).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K)
    exact originalActualAdjacentChainOnlyLiteralNode81 K c i hi 0 z hr hs
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (0 : Fin 4)).base at hr
    change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (2 : Fin 4)).base at hs
    exact False.elim (Set.disjoint_left.mp
      (originalNonadjacentChainCurvesDisjoint81 K c i hi 0 2 (Or.inl (by decide))) hr hs)
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (0 : Fin 4)).base at hr
    change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (3 : Fin 4)).base at hs
    exact False.elim (Set.disjoint_left.mp
      (originalNonadjacentChainCurvesDisjoint81 K c i hi 0 3 (Or.inl (by decide))) hr hs)
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (0 : Fin 4)).base at hr
    change z ∈ Set.range (closedFirstRatioComponentToActualFibre K c i hi).base at hs
    have he := originalActualFifthOnlyMeetsThirdChainAtLiteralNode81 K c i hi 0 z hr hs
    exact False.elim ((show (0 : Fin 4) ≠ 2 by decide) he.1)
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (1 : Fin 4)).base at hr
    change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (2 : Fin 4)).base at hs
    refine ⟨1,rfl,rfl,?_⟩
    change z = (closedVMarkedLinePoint K true 0 ≫
      closedVChainBranchToActualFibre K c i hi (1 : Fin 4)).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K)
    exact originalActualAdjacentChainOnlyLiteralNode81 K c i hi 1 z hr hs
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (1 : Fin 4)).base at hr
    change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (3 : Fin 4)).base at hs
    exact False.elim (Set.disjoint_left.mp
      (originalNonadjacentChainCurvesDisjoint81 K c i hi 1 3 (Or.inl (by decide))) hr hs)
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (1 : Fin 4)).base at hr
    change z ∈ Set.range (closedFirstRatioComponentToActualFibre K c i hi).base at hs
    have he := originalActualFifthOnlyMeetsThirdChainAtLiteralNode81 K c i hi 1 z hr hs
    exact False.elim ((show (1 : Fin 4) ≠ 2 by decide) he.1)
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (2 : Fin 4)).base at hr
    change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (3 : Fin 4)).base at hs
    refine ⟨2,rfl,rfl,?_⟩
    change z = (closedVMarkedLinePoint K true 0 ≫
      closedVChainBranchToActualFibre K c i hi (2 : Fin 4)).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K)
    exact originalActualAdjacentChainOnlyLiteralNode81 K c i hi 2 z hr hs
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (2 : Fin 4)).base at hr
    change z ∈ Set.range (closedFirstRatioComponentToActualFibre K c i hi).base at hs
    have he := originalActualFifthOnlyMeetsThirdChainAtLiteralNode81 K c i hi 2 z hr hs
    refine ⟨3,rfl,rfl,?_⟩
    rw [closedVActualNode_from_head]
    exact he.2
  · change z ∈ Set.range (closedVChainBranchToActualFibre K c i hi (3 : Fin 4)).base at hr
    change z ∈ Set.range (closedFirstRatioComponentToActualFibre K c i hi).base at hs
    have he := originalActualFifthOnlyMeetsThirdChainAtLiteralNode81 K c i hi 3 z hr hs
    exact False.elim ((show (3 : Fin 4) ≠ 2 by decide) he.1)

theorem originalActualD5NamedNodeOnBothComponents81 (j : Fin 4) :
    (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ∈
      Set.range (closedVActualComponent K c i hi (closedVReducedTreeTail j)).base ∧
    (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ∈
      Set.range (closedVActualComponent K c i hi (closedVReducedTreeHead j)).base := by
  let q : PrimeSpectrum K := ⟨⊥,Ideal.bot_prime⟩
  constructor
  · refine ⟨(closedVActualNodeTail K j).base q,?_⟩
    change _ = (closedVActualNode K c i hi j).base q
    rfl
  · refine ⟨(closedVActualNodeHead K j).base q,?_⟩
    change _ = (closedVActualNode K c i hi j).base q
    rw [closedVActualNode_from_head]
    rfl

theorem originalActualD5ExhaustiveNamedIntersectionGraph81 (r s : Fin 5) (hrs : r ≠ s)
    (z : publishedCompletedFieldFibre K c i hi (residue c)) :
    z ∈ Set.range (closedVActualComponent K c i hi r).base ∧
    z ∈ Set.range (closedVActualComponent K c i hi s).base ↔
      ∃ j : Fin 4,
        ((closedVReducedTreeTail j = r ∧ closedVReducedTreeHead j = s) ∨
          (closedVReducedTreeTail j = s ∧ closedVReducedTreeHead j = r)) ∧
        z = (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  constructor
  · rintro ⟨hr,hs⟩
    by_cases h : r.val < s.val
    · obtain ⟨j,ht,hh,hz⟩ := originalActualD5OrderedIntersection81 K c i hi r s h z hr hs
      exact ⟨j,Or.inl ⟨ht,hh⟩,hz⟩
    · have he : r.val ≠ s.val := fun e => hrs (Fin.ext e)
      have h' : s.val < r.val := by omega
      obtain ⟨j,ht,hh,hz⟩ := originalActualD5OrderedIntersection81 K c i hi s r h' z hs hr
      exact ⟨j,Or.inr ⟨ht,hh⟩,hz⟩
  · rintro ⟨j,h,rfl⟩
    rcases h with ⟨hT,hH⟩ | ⟨hT,hH⟩
    · rw [← hT, ← hH]
      exact originalActualD5NamedNodeOnBothComponents81 K c i hi j
    · rw [← hH, ← hT]
      exact (originalActualD5NamedNodeOnBothComponents81 K c i hi j).symm

#print axioms originalActualD5NamedNodeOnBothComponents81
#print axioms originalActualD5ExhaustiveNamedIntersectionGraph81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
