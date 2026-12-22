import D5ActualKMSpinPlusWallOriginalVWireCoordinates
import D5ActualKMSpinPlusWallOriginalUWireCoordinates
import HROriginalKMWireBase

/-! The literal spin-plus U/V polynomial readings both descend
through the original Wire AC+BD quotient, with exactly the actual
map from the published first cuts and native six atlas. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
open HROriginalWireBase
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallVRawWireRead : FirstUProduct K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallOldVRead K).comp (firstVRawToOldV K)

def actualKMSpinPlusWallURawWireRead : FirstUProduct K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (actualKMSpinPlusWallOldURead K).comp (firstURawToChart K)

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_kills :
    actualKMSpinPlusWallVRawWireRead K (firstUProdF K) = 0 := by
  have hz : firstVProductCutRead K (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K)
  have h : firstVRawToOldV K (firstUProdF K) = 0 :=
    (firstVProductCutToChart_read K (firstUProdF K)).symm.trans
      ((congrArg (fun z : FirstVProductCut K => firstVProductCutToChart K z) hz).trans (map_zero _))
  exact (congrArg (fun z : OldVChart K => actualKMSpinPlusWallOldVRead K z) h).trans (map_zero _)

theorem actualKMSpinPlusWallURawWireRead_kills :
    actualKMSpinPlusWallURawWireRead K (firstUProdF K) = 0 := by
  have hz : firstUProductCutRead K (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstUProdF_mem_wire K)
  have h : firstURawToChart K (firstUProdF K) = 0 :=
    (firstUProductCutToChart_read K (firstUProdF K)).symm.trans
      ((congrArg (fun z : FirstUProductCut K => firstUProductCutToChart K z) hz).trans (map_zero _))
  exact (congrArg (fun z : OldUChart K => actualKMSpinPlusWallOldURead K z) h).trans (map_zero _)

#print axioms actualKMSpinPlusWallVRawWireRead_kills
#print axioms actualKMSpinPlusWallURawWireRead_kills
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
