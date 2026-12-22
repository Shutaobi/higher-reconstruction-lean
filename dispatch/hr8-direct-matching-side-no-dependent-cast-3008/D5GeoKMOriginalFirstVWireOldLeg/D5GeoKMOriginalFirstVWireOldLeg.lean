import D5GeoKMOriginalFirstVWirePresentationEquiv
import D5GeoKMUniversalFirstActualVCutEquiv

/-! The isolated universal old V coordinate change, over the literal
original wire surface, with neither local base nor completion imported. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open W4Universal HROriginalWireBase WireSideBaseChange
universe u
variable {K : Type u} [Field K]

def originalOldVSurfaceArrow : HROriginalWireBase.Surface K →+* OldVChart K :=
  (actualFirstVCutEquiv K).toRingHom.comp (vRead K)

def originalOldVOneVarEquiv : OldVChart K ≃+* OriginalVOneVarChart K :=
  (actualFirstVCutEquiv K).symm.trans (originalVWirePresentation K)

theorem originalOldVOneVarEquiv_surface (a : HROriginalWireBase.Surface K) :
    originalOldVOneVarEquiv (K := K) (originalOldVSurfaceArrow (K := K) a) =
      sideBase (originalVWireSide K) a := by
  change originalVWirePresentation K ((actualFirstVCutEquiv K).symm
    (actualFirstVCutEquiv K (vRead K a))) = _
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (originalVWirePresentation_wire K) a

theorem originalOldVOneVarEquiv_cutRatio :
    originalOldVOneVarEquiv (K := K) (actualFirstVCutEquiv K (originalVSurface_ratio K)) =
      coord (originalVWireSide K) := by
  change originalVWirePresentation K ((actualFirstVCutEquiv K).symm
    (actualFirstVCutEquiv K (originalVSurface_ratio K))) = _
  rw [RingEquiv.symm_apply_apply]
  exact originalVWirePresentation_ratio K

#print axioms originalOldVOneVarEquiv_surface
#print axioms originalOldVOneVarEquiv_cutRatio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
