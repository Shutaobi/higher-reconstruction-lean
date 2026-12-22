import D5GeoKMOriginalFirstVCompletedDirectMapReads

/-! The literal old V chart completed over the original wire. The
generic matched-side theorem already uses the actual VChart output;
here we transport only the source-old one-variable presentation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance directPushoutVChartRing : CommRing (KMOverlap.VChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i))

theorem originalVCompletedFromSide_isPushout :
    IsPushout (CommRingCat.ofHom (sideBase (originalVWireSide K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalVCompletedFromSide c i))
      (CommRingCat.ofHom (KMOverlap.vChartScalar c i)) :=
  sideChangeToMatching_isPushout (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)
    (KMOverlap.actual c i) (originalVCompletedSide_eq_actual c i)

theorem originalOldVNativeCompleted_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalOldVNativeCompletedRead c i))
      (CommRingCat.ofHom (KMOverlap.vChartScalar c i)) := by
  refine (originalVCompletedFromSide_isPushout c i).of_iso (Iso.refl _)
    (originalOldVOneVarEquiv (K := K)).symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (originalOldVOneVarEquiv (K := K)).symm (sideBase (originalVWireSide K) a) =
      originalOldVSurfaceArrow (K := K) a
    exact (RingEquiv.symm_apply_eq _).2 (originalOldVOneVarEquiv_surface a).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    let f : OriginalVOneVarChart K →+* KMOverlap.VChart c i := originalVCompletedFromSide c i
    let e : OldVChart K ≃+* OriginalVOneVarChart K := originalOldVOneVarEquiv (K := K)
    change f z = f (e (e.symm z))
    exact congrArg f (e.apply_symm_apply z).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

#print axioms originalVCompletedFromSide_isPushout
#print axioms originalOldVNativeCompleted_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
