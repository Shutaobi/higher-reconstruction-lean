import D5ActualKMSpinPlusWallWireVProductCutData
import D5ActualOriginalWireSurfacePostcomposeThin

/-! Descend the same V reading before using the V₂ affine pivot
identification. This is the actual original `vRead`, not a new quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalWireBase
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallVRaw_descendsViaCut :
    readSurface K (actualKMSpinPlusWallVRawWireRead K) (actualKMSpinPlusWallVRawWireRead_kills K) =
      (actualKMSpinPlusWallFirstVCutRead K).comp (vRead K) :=
  actualWireReadSurface_comp_of_eq K (firstVProductCutRead K) (actualKMSpinPlusWallFirstVCutRead K)
    (actualKMSpinPlusWallVRawWireRead K) (Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K))
    (actualKMSpinPlusWallVRawWireRead_kills K) (actualKMSpinPlusWallVRaw_firstCut K)

#print axioms actualKMSpinPlusWallVRaw_descendsViaCut
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
