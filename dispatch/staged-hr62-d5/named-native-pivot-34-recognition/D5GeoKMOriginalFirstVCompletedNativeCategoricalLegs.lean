import D5GeoKMOriginalFirstVCompletedNativeMapReads

/-! The three typed ring maps comparing the two pushout presentations.
Each leg is checked separately before assembling the square. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HROriginalWireBase WireSideBaseChange W4Universal
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance originalVCompletionLegRing : CommRing (KMOverlap.VChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i))

omit [CharZero K] in
theorem originalVCompletedNative_transport_top :
    CommRingCat.ofHom (sideBase (originalVWireSide K)) ≫
        (originalOldVOneVarEquiv (K := K)).symm.toCommRingCatIso.hom =
      𝟙 _ ≫ CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)) := by
  rw [Category.id_comp]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (originalOldVOneVarEquiv (K := K)).symm (sideBase (originalVWireSide K) a) =
    originalOldVSurfaceArrow (K := K) a
  exact (RingEquiv.symm_apply_eq _).2 (originalOldVOneVarEquiv_surface a).symm

theorem originalVCompletedNative_transport_right :
    CommRingCat.ofHom (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)) ≫
        (originalVCompletedSideEquiv c i).toCommRingCatIso.hom =
      (originalOldVOneVarEquiv (K := K)).symm.toCommRingCatIso.hom ≫
        CommRingCat.ofHom (originalOldVNativeCompletedRead c i) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  let g : OriginalVOneVarChart K →+* KMOverlap.VChart c i :=
    (originalVCompletedSideEquiv c i).toRingHom.comp
      (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2))
  let e : OldVChart K ≃+* OriginalVOneVarChart K := originalOldVOneVarEquiv (K := K)
  have hz : e (e.symm z) = z := e.apply_symm_apply z
  change g z = g (e (e.symm z))
  exact congrArg g hz.symm

theorem originalVCompletedNative_transport_bottom :
    CommRingCat.ofHom (sideBase (mapSide (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2))) ≫
        (originalVCompletedSideEquiv c i).toCommRingCatIso.hom =
      𝟙 _ ≫ CommRingCat.ofHom (KMOverlap.vChartScalar c i) := by
  rw [Category.id_comp]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact originalVCompletedSideEquiv_C c i a

#print axioms originalVCompletedNative_transport_top
#print axioms originalVCompletedNative_transport_right
#print axioms originalVCompletedNative_transport_bottom
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
