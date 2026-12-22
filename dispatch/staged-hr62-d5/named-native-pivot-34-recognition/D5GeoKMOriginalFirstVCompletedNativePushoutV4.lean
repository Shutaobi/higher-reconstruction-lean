import D5GeoKMOriginalFirstVCompletedNativeCategoricalLegs

/-! Exact original completed old V pushout, assembled only from the
three checked legs. Agreement with w4OldNative is a separate theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance originalVCompletedPushoutRing : CommRing (KMOverlap.VChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i))

theorem originalOldVNativeCompleted_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalOldVNativeCompletedRead c i))
      (CommRingCat.ofHom (KMOverlap.vChartScalar c i)) := by
  refine (sideChange_isPushout (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)).of_iso
    (Iso.refl _) (originalOldVOneVarEquiv (K := K)).symm.toCommRingCatIso (Iso.refl _)
    (originalVCompletedSideEquiv c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact originalVCompletedNative_transport_top
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact originalVCompletedNative_transport_right c i
  · exact originalVCompletedNative_transport_bottom c i

#print axioms originalOldVNativeCompleted_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
