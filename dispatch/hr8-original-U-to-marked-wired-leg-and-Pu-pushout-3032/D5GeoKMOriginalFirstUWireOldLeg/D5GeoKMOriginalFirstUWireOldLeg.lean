import D5GeoKMOriginalFirstUWirePresentationEquiv
import D5GeoKMUniversalFirstActualUCutEquiv

/-! The original normalized U source arrow over the original wire, and
its exact one-variable presentation. In the normalized source Pu is
literally oldUCoeff(oldUPu), not a substituted smooth-open unit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HROriginalWireBase HROriginalWireSideRead WireSideBaseChange
universe u
variable {K : Type u} [Field K]

def originalOldUSurfaceArrow : HROriginalWireBase.Surface K →+* OldUChart K :=
  (actualFirstUCutEquiv K).toRingHom.comp (uRead K)

def originalOldUOneVarEquiv : OldUChart K ≃+* Chart (originalUWireSide K) :=
  (actualFirstUCutEquiv K).symm.trans (originalUWirePresentation K)

theorem originalOldUOneVarEquiv_surface (a : HROriginalWireBase.Surface K) :
    originalOldUOneVarEquiv (K := K) (originalOldUSurfaceArrow (K := K) a) =
      sideBase (originalUWireSide K) a := by
  change originalUWirePresentation K ((actualFirstUCutEquiv K).symm
    (actualFirstUCutEquiv K (uRead K a))) = _
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (originalUWirePresentation_wire K) a

theorem originalOldUOneVarEquiv_Pu :
    originalOldUOneVarEquiv (K := K) (oldUCoeff K (oldUPu K)) =
      originalWireSideAmbientCoeff K (originalUWireSide K) (oldUPu K) := by
  let a : FirstUProductCut K := firstUProductCutRead K (MvPolynomial.C (oldUPu K))
  have ha : actualFirstUCutEquiv K a = oldUCoeff K (oldUPu K) :=
    (firstUProductCutToChart_read K (MvPolynomial.C (oldUPu K))).trans (firstURawToChart_C K (oldUPu K))
  change originalUWirePresentation K ((actualFirstUCutEquiv K).symm (oldUCoeff K (oldUPu K))) = _
  rw [← ha, RingEquiv.symm_apply_apply]
  exact originalUWirePresentation_Pu K

#print axioms originalOldUOneVarEquiv_surface
#print axioms originalOldUOneVarEquiv_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
