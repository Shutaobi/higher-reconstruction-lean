import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedVParallelNodeSections
import HROriginalKMClosedFieldOrdinaryLineCompare
import HROriginalKMMarkedP1TestMap

/-! Exact closed-point marks on the actual branch ring maps: the
three origins of the chain and the original translated (0,1)
node of the extra marked first-ratio component. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

theorem closedOrdinaryLineTest_eval (a : K) :
    (lineRead (RingHom.id K) a).comp (closedOrdinaryPolynomialToLine K) = closedVPointValue K a := by
  apply Polynomial.ringHom_ext
  · intro b
    change lineRead (RingHom.id K) a (closedOrdinaryPolynomialToLine K (C b)) =
      closedVPointValue K a (C b)
    rw [closedOrdinaryPolynomialToLine_C, lineRead_C, closedVPointValue_C]
    rfl
  · change lineRead (RingHom.id K) a (closedOrdinaryPolynomialToLine K X) = closedVPointValue K a X
    rw [closedOrdinaryPolynomialToLine_X, lineRead_x, closedVPointValue_X]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVChainNodeRingRead (r : Fin 3) :
    (closedVPointValue K 0).comp (closedVActualRightBranch K c i hi r.castSucc) =
      (closedVPointValue K 0).comp (closedVActualLeftBranch K c i hi r.succ) := by
  apply RingHom.ext
  intro x
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi r.castSucc.succ x
  have hL : closedVActualRightBranch K c i hi r.castSucc
      (closedVActualPolynomialRead K c i hi r.castSucc.succ P) = closedVAxisRead K true 0 P :=
    closedVActualBranchRead_poly K c i hi r.castSucc.succ _ _ P
  have hR : closedVActualLeftBranch K c i hi r.succ
      (closedVActualPolynomialRead K c i hi r.succ.castSucc P) = closedVAxisRead K false 0 P :=
    closedVActualBranchRead_poly K c i hi r.succ.castSucc _ _ P
  change closedVPointValue K 0 (closedVActualRightBranch K c i hi r.castSucc
      (closedVActualPolynomialRead K c i hi r.castSucc.succ P)) =
    closedVPointValue K 0 (closedVActualLeftBranch K c i hi r.succ
      (closedVActualPolynomialRead K c i hi r.succ.castSucc P))
  rw [hL,hR]
  exact (closedVParallelNode_value K true 0 P).symm

theorem closedVFirstRatioNodeRingRead :
    (closedVPointValue K 1).comp (closedVActualLeftBranch K c i hi (2 : Fin 4)) =
      (closedVPointValue K 0).comp (closedVActualTranslatedTwo K c i hi) := by
  apply RingHom.ext
  intro x
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi 2 x
  have hL : closedVActualLeftBranch K c i hi (2 : Fin 4) (closedVActualPolynomialRead K c i hi 2 P) =
      closedVAxisRead K false 0 P := closedVActualBranchRead_poly K c i hi 2 _ _ P
  have hR : closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi 2 P) =
      closedVAxisRead K true 1 P := closedVActualBranchRead_poly K c i hi 2 _ _ P
  change closedVPointValue K 1 (closedVActualLeftBranch K c i hi (2 : Fin 4)
      (closedVActualPolynomialRead K c i hi 2 P)) =
    closedVPointValue K 0 (closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi 2 P))
  rw [hL,hR]
  exact closedVParallelNode_value K true 1 P

#print axioms closedOrdinaryLineTest_eval
#print axioms closedVChainNodeRingRead
#print axioms closedVFirstRatioNodeRingRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
