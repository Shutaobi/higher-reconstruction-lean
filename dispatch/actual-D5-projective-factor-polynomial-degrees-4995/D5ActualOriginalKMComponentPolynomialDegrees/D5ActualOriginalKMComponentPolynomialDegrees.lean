import D5ActualOriginalKMChainComponentSlots
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Degree of the dehomogenized ratio polynomials on the actual
original marked exceptional components. The projective pullback
degree uses these affine reads and the actual P¹ gluing, not a
claim that an arbitrary chart polynomial controls a curve. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

def actualResidualDegreeOnFifth (j : Fin 4) : ℕ := ![2,1,0,1] j

theorem actualKMFifthSlotValue_degree (j : Fin 4) :
    (actualKMFifthSlotValue (K:=K) j).natDegree = actualResidualDegreeOnFifth j := by
  fin_cases j <;> simp [actualKMFifthSlotValue, actualResidualDegreeOnFifth]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualOriginalFifthComponent_both_slotDegrees (j : Fin 4) :
    (closedVActualTranslatedTwo K c i hi (actualOriginalClosedProjectiveRatio K c i hi 2 j)).natDegree =
      actualResidualDegreeOnFifth j ∧
    (closedVActualTranslatedThree K c i hi (actualOriginalClosedProjectiveRatio K c i hi 3 j)).natDegree =
      actualResidualDegreeOnFifth j := by
  rw [actualOriginalFifthComponent_two_slots, actualOriginalFifthComponent_three_slots,
    actualKMFifthSlotValue_degree]
  exact ⟨rfl,rfl⟩

theorem actualOriginalKMChainComponent_both_slotDegrees (a j : Fin 4) :
    (closedVActualLeftBranch K c i hi a
      (actualOriginalClosedProjectiveRatio K c i hi a.castSucc j)).natDegree = (if j = a then 1 else 0) ∧
    (closedVActualRightBranch K c i hi a
      (actualOriginalClosedProjectiveRatio K c i hi a.succ j)).natDegree = (if j = a then 1 else 0) := by
  rw [actualOriginalKMChainComponent_left_slots, actualOriginalKMChainComponent_right_slots]
  by_cases h : j = a <;> simp [h]

#print axioms actualKMFifthSlotValue_degree
#print axioms actualOriginalFifthComponent_both_slotDegrees
#print axioms actualOriginalKMChainComponent_both_slotDegrees
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
