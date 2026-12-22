import D5ActualKMSpinPlusWallUSixthNormalForms
import D5ActualKMSpinPlusWallOriginalUSixthOpen
import D5GeoKMUniversalFirstActualUCutForward

/-! The actual sixth chart reads the same constant original wire
X̂,Ŷ,Z on the spin-plus U principal piece. The old A variable is
eliminated using its checked chart formula and the actual P=Q=0. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallOldURead : OldUChart K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (actualKMSpinPlusWallOriginalUSixthRead K).comp (oldUPrincipalRead K)

theorem actualKMSpinPlusWallOldURead_base (a : OldUBase K) :
    actualKMSpinPlusWallOldURead K (oldUCoeff K a) =
      actualKMSpinPlusWallUSixthBaseToOpen K a :=
  actualKMSpinPlusWallOriginalUSixthRead_base K a

theorem actualKMSpinPlusWallOldURead_A :
    actualKMSpinPlusWallOldURead K (oldUA K) = 0 := by
  let a := 2 * (oldUP K + oldUV K * oldUQ K)
  have he : actualKMSpinPlusWallUSixthBaseRead K a = 0 := by
    simp only [a, map_mul, map_add, actualKMSpinPlusWallUSixthBaseRead_P,
      actualKMSpinPlusWallUSixthBaseRead_Q, mul_zero, add_zero]
  have h0 : actualKMSpinPlusWallUSixthBaseToOpen K (2 * (oldUP K + oldUV K * oldUQ K)) = 0 :=
    (congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
      algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) he).trans (map_zero _)
  have ha : oldUPuEliminationEquiv K (oldUPrincipalRead K (oldUA K)) = oldU_AEliminated K :=
    (oldUPuToBasePuH_read K (oldUA K)).trans (oldUTriToBase_A K)
  calc
    _ = actualKMSpinPlusWallUSixthOpenRead K (oldU_AEliminated K) :=
      congrArg (fun z : OldUBasePuH K => actualKMSpinPlusWallUSixthOpenRead K z) ha
    _ = _ := by
      rw [oldU_AEliminated, map_mul, map_neg, actualKMSpinPlusWallUSixthOpenRead_base, h0, neg_zero, zero_mul]

theorem actualKMSpinPlusWallOldURead_WireX :
    actualKMSpinPlusWallOldURead K (firstURawToChart K (firstUProdX K)) = 0 := by
  rw [firstURawToChart_X, map_add, actualKMSpinPlusWallOldURead_A, zero_add, actualKMSpinPlusWallOldURead_base]
  exact (congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
    algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (actualKMSpinPlusWallUSixthBaseRead_P K)).trans (map_zero _)

theorem actualKMSpinPlusWallOldURead_WireY :
    actualKMSpinPlusWallOldURead K (firstURawToChart K (firstUProdY K)) =
      algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)
        (-C (actualKMSpinPlusB K 0 * actualKMSpinPlusB K 1 * actualKMSpinPlusB K 2)) := by
  rw [firstURawToChart_Y, map_add, map_mul, actualKMSpinPlusWallOldURead_A, mul_zero, zero_add,
    actualKMSpinPlusWallOldURead_base]
  exact congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
    algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (actualKMSpinPlusWallUSixthBaseRead_S K)

theorem actualKMSpinPlusWallOldURead_WireZ :
    actualKMSpinPlusWallOldURead K (firstURawToChart K (MvPolynomial.C (oldUZ K))) =
      algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)
        (-C ((actualKMSpinPlusB K 3)^2)) := by
  rw [firstURawToChart_C, actualKMSpinPlusWallOldURead_base]
  exact congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
    algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (actualKMSpinPlusWallUSixthBaseRead_Z K)

#print axioms actualKMSpinPlusWallOldURead_base
#print axioms actualKMSpinPlusWallOldURead_A
#print axioms actualKMSpinPlusWallOldURead_WireX
#print axioms actualKMSpinPlusWallOldURead_WireY
#print axioms actualKMSpinPlusWallOldURead_WireZ
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
