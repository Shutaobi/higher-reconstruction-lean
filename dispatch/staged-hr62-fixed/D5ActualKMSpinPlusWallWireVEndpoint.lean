import D5ActualKMSpinPlusWallWireRawCuts
import D5ActualOriginalWireSurfacePostcomposeThin
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Exact original V cut on the fifth wall, without re-elaborating a
concrete quotient-ext proof for the large affine tower. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial HROriginalWireBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallVRawToOriginalWire :
    readSurface K (actualKMSpinPlusWallVRawWireRead K) (actualKMSpinPlusWallVRawWireRead_kills K) =
      (actualKMSpinPlusWallPivotRead K).comp (originalPivotSurfaceScalar K 2) := by
  let A := Polynomial (ActualKMSpinPlusWallBase K)
  let F := firstVProductCutRead K
  let e : FirstVProductCut K →+* OldVChart K := firstVProductCutToChart K
  let t : OldVChart K →+* A := actualKMSpinPlusWallOldVRead K
  let g : FirstVProductCut K →+* A := t.comp e
  have h : actualKMSpinPlusWallVRawWireRead K = g.comp F := by
    apply RingHom.ext
    intro z
    change t (firstVRawToOldV K z) = t (e (F z))
    exact congrArg t (firstVProductCutToChart_read K z).symm
  have hf : F (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K)
  calc
    _ = g.comp (vRead K) :=
      actualWireReadSurface_comp_of_eq K F g (actualKMSpinPlusWallVRawWireRead K)
        hf (actualKMSpinPlusWallVRawWireRead_kills K) h
    _ = _ := rfl

#print axioms actualKMSpinPlusWallVRawToOriginalWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
