import HROriginalKMClosedFibreActualComponentNodeReads
import HROriginalKMClosedVChainBranchScheme
import HROriginalKMClosedFirstRatioComponentScheme
import HROriginalKMClosedReducedTreeIncidence

/-! The D5 incidence is instantiated by actual morphisms from
Spec K into the *same original closed fibre*, evaluated on its
five genuine component maps. It is not an abstract graph fitted
after computing only the number of components. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular
open HROriginalKMPrincipalRingScheme HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def closedVActualComponent (r : Fin 5) : markedP1 K ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  if h : r.val < 4 then closedVChainBranchToActualFibre K c i hi ⟨r.val,h⟩
  else closedFirstRatioComponentToActualFibre K c i hi

def closedVMarkedLinePoint (b : Bool) (a : K) : Spec (CommRingCat.of K) ⟶ markedP1 K :=
  lineTestChart (RingHom.id K) a ≫ lineInclude K b

private theorem closedVChainNodeActual_agrees (r : Fin 3) :
    closedVMarkedLinePoint K true 0 ≫ closedVChainBranchToActualFibre K c i hi r.castSucc =
      closedVMarkedLinePoint K false 0 ≫ closedVChainBranchToActualFibre K c i hi r.succ := by
  have h :
      lineTestChart (RingHom.id K) 0 ≫ closedVChainBranchRightMap K c i hi r.castSucc =
      lineTestChart (RingHom.id K) 0 ≫ closedVChainBranchLeftMap K c i hi r.succ := by
    change exactSpecMap (lineRead (RingHom.id K) 0) ≫
        exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualRightBranch K c i hi r.castSucc)) =
      exactSpecMap (lineRead (RingHom.id K) 0) ≫
        exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi r.succ))
    rw [exactSpecMap, exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, RingHom.comp_assoc,
      closedOrdinaryLineTest_eval, closedVChainNodeRingRead]
  rw [closedVMarkedLinePoint, closedVMarkedLinePoint, Category.assoc, Category.assoc,
    closedVChainBranchToActualFibre_right, closedVChainBranchToActualFibre_left,
    ← Category.assoc, ← Category.assoc, h]

private theorem closedVFirstRatioNodeActual_agrees :
    closedVMarkedLinePoint K false 1 ≫ closedVChainBranchToActualFibre K c i hi 2 =
      closedVMarkedLinePoint K true 0 ≫ closedFirstRatioComponentToActualFibre K c i hi := by
  have h :
      lineTestChart (RingHom.id K) 1 ≫ closedVChainBranchLeftMap K c i hi 2 =
      lineTestChart (RingHom.id K) 0 ≫ closedFirstRatioComponentRight K c i hi := by
    change exactSpecMap (lineRead (RingHom.id K) 1) ≫
        exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualLeftBranch K c i hi 2)) =
      exactSpecMap (lineRead (RingHom.id K) 0) ≫
        exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi))
    rw [exactSpecMap, exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, RingHom.comp_assoc,
      closedOrdinaryLineTest_eval, closedOrdinaryLineTest_eval, closedVFirstRatioNodeRingRead]
  rw [closedVMarkedLinePoint, closedVMarkedLinePoint, Category.assoc, Category.assoc,
    closedVChainBranchToActualFibre_left, closedFirstRatioComponentToActualFibre_right,
    ← Category.assoc, ← Category.assoc, h]

def closedVActualNodeTail (j : Fin 4) : Spec (CommRingCat.of K) ⟶ markedP1 K :=
  if j.val < 3 then closedVMarkedLinePoint K true 0 else closedVMarkedLinePoint K false 1

def closedVActualNodeHead (j : Fin 4) : Spec (CommRingCat.of K) ⟶ markedP1 K :=
  if j.val < 3 then closedVMarkedLinePoint K false 0 else closedVMarkedLinePoint K true 0

theorem closedVActualNodeIncidence (j : Fin 4) :
    closedVActualNodeTail K j ≫ closedVActualComponent K c i hi (closedVReducedTreeTail j) =
      closedVActualNodeHead K j ≫ closedVActualComponent K c i hi (closedVReducedTreeHead j) := by
  fin_cases j
  · exact closedVChainNodeActual_agrees K c i hi 0
  · exact closedVChainNodeActual_agrees K c i hi 1
  · exact closedVChainNodeActual_agrees K c i hi 2
  · exact closedVFirstRatioNodeActual_agrees K c i hi

def closedVActualNode (j : Fin 4) : Spec (CommRingCat.of K) ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  closedVActualNodeTail K j ≫ closedVActualComponent K c i hi (closedVReducedTreeTail j)

theorem closedVActualNode_from_head (j : Fin 4) :
    closedVActualNode K c i hi j =
      closedVActualNodeHead K j ≫ closedVActualComponent K c i hi (closedVReducedTreeHead j) :=
  closedVActualNodeIncidence K c i hi j

#print axioms closedVActualNodeIncidence
#print axioms closedVActualNode_from_head
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
