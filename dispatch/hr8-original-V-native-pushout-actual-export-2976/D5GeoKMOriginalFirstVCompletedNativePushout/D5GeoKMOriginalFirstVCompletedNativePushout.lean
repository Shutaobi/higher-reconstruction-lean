import D5GeoKMOriginalFirstVCompletedWireSide
import D5GeoKMOriginalFirstVWirePresentationEquiv
import D5GeoKMW4NativeSpecialization

/-! Transport the literal original V cut pushout over the completed
original wire target to the existing VChart. The arrow from OldVChart
is initially defined by the one-variable presentation and the precise
four-coefficient equality; its comparison to independently defined
w4OldNative is a separate generator lemma. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Weyl Singular W4Universal
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private def sideEquivOfEq {R : Type u} [CommRing R] {d e : Side R} (h : d = e) :
    Chart d ≃+* Chart e := by
  subst e
  exact RingEquiv.refl _

private theorem sideEquivOfEq_C {R : Type u} [CommRing R] {d e : Side R} (h : d = e) (a : R) :
    sideEquivOfEq h (sideBase d a) = sideBase e a := by
  subst e
  rfl

private theorem sideEquivOfEq_X {R : Type u} [CommRing R] {d e : Side R} (h : d = e) :
    sideEquivOfEq h (coord d) = coord e := by
  subst e
  rfl

def originalVCompletedSideEquiv :
    Chart (mapSide (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)) ≃+* KMOverlap.VChart c i :=
  sideEquivOfEq (originalVCompletedSide_eq_actual c i)

def originalOldVSurfaceArrow : HROriginalWireBase.Surface K →+* OldVChart K :=
  (actualFirstVCutEquiv K).toRingHom.comp (vRead K)

def originalOldVOneVarEquiv : OldVChart K ≃+* OriginalVOneVarChart K :=
  (actualFirstVCutEquiv K).symm.trans (originalVWirePresentation K)

omit [CharZero K] in
theorem originalOldVOneVarEquiv_surface (a : HROriginalWireBase.Surface K) :
    originalOldVOneVarEquiv (K := K) (originalOldVSurfaceArrow (K := K) a) =
      sideBase (originalVWireSide K) a := by
  change originalVWirePresentation K ((actualFirstVCutEquiv K).symm
    (actualFirstVCutEquiv K (vRead K a))) = _
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (originalVWirePresentation_wire K) a

def originalOldVNativeCompletedRead : OldVChart K →+* KMOverlap.VChart c i :=
  (originalVCompletedSideEquiv c i).toRingHom.comp
    ((sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)).comp
      (originalOldVOneVarEquiv (K := K)).toRingHom)

theorem originalOldVNativeCompletedRead_surface (a : HROriginalWireBase.Surface K) :
    originalOldVNativeCompletedRead c i (originalOldVSurfaceArrow (K := K) a) =
      KMOverlap.vChartScalar c i (wireToActualCompletedTarget c i.1 i.2 a) := by
  change originalVCompletedSideEquiv c i
    (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)
      (originalOldVOneVarEquiv (K := K) (originalOldVSurfaceArrow (K := K) a))) = _
  rw [originalOldVOneVarEquiv_surface, sideChange_C]
  exact sideEquivOfEq_C (originalVCompletedSide_eq_actual c i) _

theorem originalOldVNativeCompletedRead_cutRatio :
    originalOldVNativeCompletedRead c i (actualFirstVCutEquiv K (originalVSurface_ratio K)) =
      coord (actual c i) := by
  change originalVCompletedSideEquiv c i
    (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)
      (originalVWirePresentation K ((actualFirstVCutEquiv K).symm
        (actualFirstVCutEquiv K (originalVSurface_ratio K))))) = _
  rw [RingEquiv.symm_apply_apply, originalVWirePresentation_ratio, sideChange_X]
  exact sideEquivOfEq_X (originalVCompletedSide_eq_actual c i)

theorem originalOldVNativeCompleted_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalOldVNativeCompletedRead c i))
      (CommRingCat.ofHom (KMOverlap.vChartScalar c i)) := by
  refine (sideChange_isPushout (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)).of_iso
    (Iso.refl _) (originalOldVOneVarEquiv (K := K)).symm.toCommRingCatIso (Iso.refl _)
    (originalVCompletedSideEquiv c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (originalOldVOneVarEquiv (K := K)).symm (sideBase (originalVWireSide K) a) =
      originalOldVSurfaceArrow (K := K) a
    rw [← originalOldVOneVarEquiv_surface a, RingEquiv.symm_apply_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change originalVCompletedSideEquiv c i
      (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2) z) =
        originalOldVNativeCompletedRead c i ((originalOldVOneVarEquiv (K := K)).symm z)
    change _ = originalVCompletedSideEquiv c i
      (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)
        (originalOldVOneVarEquiv (K := K) ((originalOldVOneVarEquiv (K := K)).symm z)))
    rw [RingEquiv.apply_symm_apply]
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact sideEquivOfEq_C (originalVCompletedSide_eq_actual c i) a

#print axioms originalOldVOneVarEquiv_surface
#print axioms originalOldVNativeCompletedRead_surface
#print axioms originalOldVNativeCompletedRead_cutRatio
#print axioms originalOldVNativeCompleted_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
