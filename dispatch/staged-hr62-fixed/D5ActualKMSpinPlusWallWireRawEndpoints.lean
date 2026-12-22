import D5ActualKMSpinPlusWallOriginalVWireCoordinates
import D5ActualKMSpinPlusWallOriginalUWireCoordinates
import HROriginalKMSecondChartOriginalSurfaceRing

/-! The literal spin-plus U/V polynomial readings both descend
through the original Wire AC+BD quotient, with exactly the actual
map from the published first cuts and native six atlas. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
open HROriginalWireBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallVRawWireRead : FirstUProduct K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallOldVRead K).comp (firstVRawToOldV K)

def actualKMSpinPlusWallURawWireRead : FirstUProduct K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (actualKMSpinPlusWallOldURead K).comp (firstURawToChart K)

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

theorem actualKMSpinPlusWallVRawToOriginalWire :
    readSurface K (actualKMSpinPlusWallVRawWireRead K) (actualKMSpinPlusWallVRawWireRead_kills K) =
      (actualKMSpinPlusWallPivotRead K).comp (originalPivotSurfaceScalar K 2) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change readSurface K (actualKMSpinPlusWallVRawWireRead K) (actualKMSpinPlusWallVRawWireRead_kills K)
      (Ideal.Quotient.mk (EquationIdeal K) a) =
    actualKMSpinPlusWallOldVRead K
      (firstVProductCutToChart K (vRead K (Ideal.Quotient.mk (EquationIdeal K) a)))
  simp only [vRead, readSurface, Ideal.Quotient.lift_mk, RingHom.comp_apply, actualKMSpinPlusWallVRawWireRead,
    firstVProductCutToChart_read]

theorem actualKMSpinPlusWallURawToOriginalWire :
    readSurface K (actualKMSpinPlusWallURawWireRead K) (actualKMSpinPlusWallURawWireRead_kills K) =
      (actualKMSpinPlusWallOriginalUSixthRead K).comp (originalSixthSurfaceScalar K) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change readSurface K (actualKMSpinPlusWallURawWireRead K) (actualKMSpinPlusWallURawWireRead_kills K)
      (Ideal.Quotient.mk (EquationIdeal K) a) =
    actualKMSpinPlusWallOldURead K
      (firstUProductCutToChart K (uRead K (Ideal.Quotient.mk (EquationIdeal K) a)))
  simp only [uRead, readSurface, Ideal.Quotient.lift_mk, RingHom.comp_apply, actualKMSpinPlusWallURawWireRead,
    firstUProductCutToChart_read]

#print axioms actualKMSpinPlusWallVRawWireRead_kills
#print axioms actualKMSpinPlusWallURawWireRead_kills
#print axioms actualKMSpinPlusWallVRawToOriginalWire
#print axioms actualKMSpinPlusWallURawToOriginalWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
