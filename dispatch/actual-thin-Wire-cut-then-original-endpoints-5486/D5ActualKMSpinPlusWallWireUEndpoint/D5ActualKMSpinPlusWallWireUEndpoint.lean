import D5ActualKMSpinPlusWallWireRawCuts
import D5ActualOriginalWireSurfacePostcomposeThin
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Exact original U cut on the fifth wall, without re-elaborating a
concrete quotient-ext proof for the large affine tower. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial HROriginalWireBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallURawToOriginalWire :
    readSurface K (actualKMSpinPlusWallURawWireRead K) (actualKMSpinPlusWallURawWireRead_kills K) =
      (actualKMSpinPlusWallOriginalUSixthRead K).comp (originalSixthSurfaceScalar K) := by
  let A := ActualKMSpinPlusWallUSixthOpen K
  let F := firstUProductCutRead K
  let e : FirstUProductCut K →+* OldUChart K := firstUProductCutToChart K
  let t : OldUChart K →+* A := actualKMSpinPlusWallOldURead K
  let g : FirstUProductCut K →+* A := t.comp e
  have h : actualKMSpinPlusWallURawWireRead K = g.comp F := by
    apply RingHom.ext
    intro z
    change t (firstURawToChart K z) = t (e (F z))
    exact congrArg t (firstUProductCutToChart_read K z).symm
  have hf : F (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstUProdF_mem_wire K)
  calc
    _ = g.comp (uRead K) :=
      actualWireReadSurface_comp_of_eq K F g (actualKMSpinPlusWallURawWireRead K)
        hf (actualKMSpinPlusWallURawWireRead_kills K) h
    _ = _ := rfl

#print axioms actualKMSpinPlusWallURawToOriginalWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
