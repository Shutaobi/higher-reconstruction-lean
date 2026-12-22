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

local instance originalVCompletionExplicitRing : CommRing (KMOverlap.VChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i))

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

theorem originalVCompletedSideEquiv_C (a : Local.BaseRing c) :
    originalVCompletedSideEquiv c i
      (sideBase (mapSide (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)) a) =
        KMOverlap.vChartScalar c i a :=
  sideEquivOfEq_C (originalVCompletedSide_eq_actual c i) a

theorem originalVCompletedSideEquiv_X :
    originalVCompletedSideEquiv c i
      (coord (mapSide (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2))) =
        coord (actual c i) :=
  sideEquivOfEq_X (originalVCompletedSide_eq_actual c i)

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

#print axioms originalVCompletedSideEquiv_C
#print axioms originalVCompletedSideEquiv_X
#print axioms originalOldVOneVarEquiv_surface
#print axioms originalOldVNativeCompletedRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
