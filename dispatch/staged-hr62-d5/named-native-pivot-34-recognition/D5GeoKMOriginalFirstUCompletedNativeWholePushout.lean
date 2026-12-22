import D5GeoKMOriginalFirstUWireOldLeg
import D5GeoKMOriginalFirstUCompletedSidePu

/-! The actual reciprocal U chart of the first blow-up as a completed
pushout over the literal original wire. This changes only the source
presentation. The native output is already Chart(actual.rev). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance completedWholeURing : CommRing (ActualUCompletedChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i).rev)

def originalOldUCompletedRead : OldUChart K →+* ActualUCompletedChart c i :=
  (originalUCompletedFromSide c i).comp (originalOldUOneVarEquiv (K := K)).toRingHom

theorem originalOldUCompletedRead_surface (a : HROriginalWireBase.Surface K) :
    originalOldUCompletedRead c i (originalOldUSurfaceArrow (K := K) a) =
      sideBase (KMOverlap.actual c i).rev (wireToActualCompletedTarget c i.1 i.2 a) := by
  change originalUCompletedFromSide c i
    (originalOldUOneVarEquiv (K := K) (originalOldUSurfaceArrow (K := K) a)) = _
  rw [originalOldUOneVarEquiv_surface, originalUCompletedFromSide_C]

theorem originalOldUCompletedRead_Pu :
    originalOldUCompletedRead c i (oldUCoeff K (oldUPu K)) = actualUCompletedPu c i := by
  change originalUCompletedFromSide c i (originalOldUOneVarEquiv (K := K) (oldUCoeff K (oldUPu K))) = _
  rw [originalOldUOneVarEquiv_Pu, originalUSidePu_read, originalUCompletedFromSide_Pu]

theorem originalUCompletedFromSide_isPushout :
    IsPushout (CommRingCat.ofHom (sideBase (originalUWireSide K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalUCompletedFromSide c i))
      (CommRingCat.ofHom (sideBase (KMOverlap.actual c i).rev)) :=
  sideChangeToMatching_isPushout (originalUWireSide K) (wireToActualCompletedTarget c i.1 i.2)
    (KMOverlap.actual c i).rev (originalUCompletedSide_eq_actualRev c i)

theorem originalOldUCompleted_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldUSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalOldUCompletedRead c i))
      (CommRingCat.ofHom (sideBase (KMOverlap.actual c i).rev)) := by
  refine (originalUCompletedFromSide_isPushout c i).of_iso (Iso.refl _)
    (originalOldUOneVarEquiv (K := K)).symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (originalOldUOneVarEquiv (K := K)).symm (sideBase (originalUWireSide K) a) =
      originalOldUSurfaceArrow (K := K) a
    exact (RingEquiv.symm_apply_eq _).2 (originalOldUOneVarEquiv_surface a).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    let f : Chart (originalUWireSide K) →+* ActualUCompletedChart c i := originalUCompletedFromSide c i
    let e : OldUChart K ≃+* Chart (originalUWireSide K) := originalOldUOneVarEquiv (K := K)
    change f z = f (e (e.symm z))
    exact congrArg f (e.apply_symm_apply z).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

#print axioms originalOldUCompletedRead_surface
#print axioms originalOldUCompletedRead_Pu
#print axioms originalUCompletedFromSide_isPushout
#print axioms originalOldUCompleted_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
