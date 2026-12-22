import HROriginalKMClosedFibreActualComponentIncidence
import HROriginalKMClosedVChainBranchCartesian
import HROriginalKMClosedFirstRatioVThreeScheme

/-! The four actual ordinary nodes are distinct on the same closed
fibre. V₂ and V₃ membership already separates them: the translated
node is in both, and each other node is in at most one of these
two original opens. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem markedPoint_chain_left_mem (j : Fin 4) (t : K) (x : Spec (CommRingCat.of K)) :
    (closedVMarkedLinePoint K false t ≫ closedVChainBranchToActualFibre K c i hi j).base x ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)).base := by
  rw [closedVMarkedLinePoint, Category.assoc, closedVChainBranchToActualFibre_left, ← Category.assoc]
  exact ⟨(lineTestChart (RingHom.id K) t ≫ closedVChainBranchLeftMap K c i hi j).base x,rfl⟩

private theorem markedPoint_chain_right_mem (j : Fin 4) (t : K) (x : Spec (CommRingCat.of K)) :
    (closedVMarkedLinePoint K true t ≫ closedVChainBranchToActualFibre K c i hi j).base x ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)).base := by
  rw [closedVMarkedLinePoint, Category.assoc, closedVChainBranchToActualFibre_right, ← Category.assoc]
  exact ⟨(lineTestChart (RingHom.id K) t ≫ closedVChainBranchRightMap K c i hi j).base x,rfl⟩

private theorem markedPoint_chain_out (j : Fin 4) (a : Option (Fin 5)) (b : Bool) (t : K) (x : Spec (CommRingCat.of K))
    (hL : a ≠ some j.castSucc) (hR : a ≠ some j.succ) :
    (closedVMarkedLinePoint K b t ≫ closedVChainBranchToActualFibre K c i hi j).base x ∉
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base := by
  intro h
  change (closedVMarkedLinePoint K b t).base x ∈ (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
    Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base at h
  rw [closedVChainBranch_other_inverseEmpty K c i hi j a hL hR] at h
  exact h

private theorem translatedNode_VThree_mem (x : Spec (CommRingCat.of K)) :
    (closedVActualNode K c i hi 3).base x ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base := by
  rw [closedVActualNode_from_head K c i hi 3]
  change (closedVMarkedLinePoint K true 0 ≫ closedFirstRatioComponentToActualFibre K c i hi).base x ∈ _
  rw [closedVMarkedLinePoint, Category.assoc, closedFirstRatioComponentToActualFibre_VThree, ← Category.assoc]
  exact ⟨(lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioVThreeMap K c i hi).base x,rfl⟩

theorem closedVActualNode_mem_VTwo (a : Fin 4) (x : Spec (CommRingCat.of K)) :
    (closedVActualNode K c i hi a).base x ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base ↔
    a = 1 ∨ a = 3 := by
  fin_cases a
  · have h : (closedVActualNode K c i hi (0 : Fin 4)).base x ∉
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base :=
      markedPoint_chain_out K c i hi 0 (some 2) true 0 x (by decide) (by decide)
    change _ ↔ (0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3
    have hbad : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) := by decide
    exact ⟨fun hx => (h hx).elim, fun hx => (hbad hx).elim⟩
  · have h : (closedVActualNode K c i hi (1 : Fin 4)).base x ∈
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base :=
      markedPoint_chain_right_mem K c i hi 1 0 x
    exact ⟨fun _ => Or.inl rfl, fun _ => h⟩
  · have h : (closedVActualNode K c i hi (2 : Fin 4)).base x ∉
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base := by
      rw [closedVActualNode_from_head K c i hi 2]
      exact markedPoint_chain_out K c i hi 3 (some 2) false 0 x (by decide) (by decide)
    change _ ↔ (2 : Fin 4) = 1 ∨ (2 : Fin 4) = 3
    have hbad : ¬ ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 3) := by decide
    exact ⟨fun hx => (h hx).elim, fun hx => (hbad hx).elim⟩
  · have h : (closedVActualNode K c i hi (3 : Fin 4)).base x ∈
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base :=
      markedPoint_chain_left_mem K c i hi 2 1 x
    exact ⟨fun _ => Or.inr rfl,fun _ => h⟩

theorem closedVActualNode_mem_VThree (a : Fin 4) (x : Spec (CommRingCat.of K)) :
    (closedVActualNode K c i hi a).base x ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base ↔
    a = 2 ∨ a = 3 := by
  fin_cases a
  · have h : (closedVActualNode K c i hi (0 : Fin 4)).base x ∉
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base :=
      markedPoint_chain_out K c i hi 0 (some 3) true 0 x (by decide) (by decide)
    change _ ↔ (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3
    have hbad : ¬ ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) := by decide
    exact ⟨fun hx => (h hx).elim, fun hx => (hbad hx).elim⟩
  · have h : (closedVActualNode K c i hi (1 : Fin 4)).base x ∉
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base :=
      markedPoint_chain_out K c i hi 1 (some 3) true 0 x (by decide) (by decide)
    change _ ↔ (1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3
    have hbad : ¬ ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) := by decide
    exact ⟨fun hx => (h hx).elim, fun hx => (hbad hx).elim⟩
  · have h : (closedVActualNode K c i hi (2 : Fin 4)).base x ∈
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base :=
      markedPoint_chain_right_mem K c i hi 2 0 x
    exact ⟨fun _ => Or.inl rfl,fun _ => h⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => translatedNode_VThree_mem K c i hi x⟩

theorem closedVActualNode_pointsDistinct (x : Spec (CommRingCat.of K)) :
    Function.Injective (fun a : Fin 4 => (closedVActualNode K c i hi a).base x) := by
  intro a b h
  have h₂ := (closedVActualNode_mem_VTwo K c i hi a x).symm.trans
    ((congrArg (fun z => z ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base) h).to_iff.trans
      (closedVActualNode_mem_VTwo K c i hi b x))
  have h₃ := (closedVActualNode_mem_VThree K c i hi a x).symm.trans
    ((congrArg (fun z => z ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base) h).to_iff.trans
      (closedVActualNode_mem_VThree K c i hi b x))
  fin_cases a <;> fin_cases b <;> simp_all

#print axioms closedVActualNode_mem_VTwo
#print axioms closedVActualNode_mem_VThree
#print axioms closedVActualNode_pointsDistinct
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
