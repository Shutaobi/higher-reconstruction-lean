import D5GeoKMOriginalFirstVCompletedNativeMap

/-! Exact scalar and ratio reads of the independently constructed completed map. -/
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

theorem originalOldVNativeCompletedRead_surface (a : HROriginalWireBase.Surface K) :
    originalOldVNativeCompletedRead c i (originalOldVSurfaceArrow (K := K) a) =
      KMOverlap.vChartScalar c i (wireToActualCompletedTarget c i.1 i.2 a) := by
  change originalVCompletedSideEquiv c i
    (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)
      (originalOldVOneVarEquiv (K := K) (originalOldVSurfaceArrow (K := K) a))) = _
  rw [originalOldVOneVarEquiv_surface, sideChange_C]
  exact originalVCompletedSideEquiv_C c i _

theorem originalOldVNativeCompletedRead_cutRatio :
    originalOldVNativeCompletedRead c i (actualFirstVCutEquiv K (originalVSurface_ratio K)) =
      coord (actual c i) := by
  change originalVCompletedSideEquiv c i
    (sideChange (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)
      (originalVWirePresentation K ((actualFirstVCutEquiv K).symm
        (actualFirstVCutEquiv K (originalVSurface_ratio K))))) = _
  rw [RingEquiv.symm_apply_apply, originalVWirePresentation_ratio, sideChange_X]
  exact originalVCompletedSideEquiv_X c i

#print axioms originalOldVNativeCompletedRead_surface
#print axioms originalOldVNativeCompletedRead_cutRatio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
