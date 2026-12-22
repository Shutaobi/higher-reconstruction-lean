import D5GeoKMOriginalFirstVCompletedDirectMap

/-! Anchor the new direct old V map on the same original Surface and
the literal old V ratio. The two computations are independent of the
categorical pushout proof. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open W4Universal HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem originalVCompletedFromSide_C (a : HROriginalWireBase.Surface K) :
    originalVCompletedFromSide c i (sideBase (originalVWireSide K) a) =
      KMOverlap.vChartScalar c i (wireToActualCompletedTarget c i.1 i.2 a) :=
  sideChangeToMatching_C (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2) (KMOverlap.actual c i)
    (originalVCompletedSide_eq_actual c i) a

theorem originalVCompletedFromSide_X :
    originalVCompletedFromSide c i (coord (originalVWireSide K)) = coord (actual c i) :=
  sideChangeToMatching_X (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2) (KMOverlap.actual c i)
    (originalVCompletedSide_eq_actual c i)

theorem originalOldVNativeCompletedRead_surface (a : HROriginalWireBase.Surface K) :
    originalOldVNativeCompletedRead c i (originalOldVSurfaceArrow (K := K) a) =
      KMOverlap.vChartScalar c i (wireToActualCompletedTarget c i.1 i.2 a) := by
  change originalVCompletedFromSide c i
    (originalOldVOneVarEquiv (K := K) (originalOldVSurfaceArrow (K := K) a)) = _
  rw [originalOldVOneVarEquiv_surface, originalVCompletedFromSide_C]

theorem originalOldVNativeCompletedRead_cutRatio :
    originalOldVNativeCompletedRead c i (actualFirstVCutEquiv K (originalVSurface_ratio K)) =
      coord (actual c i) := by
  change originalVCompletedFromSide c i
    (originalOldVOneVarEquiv (K := K) (actualFirstVCutEquiv K (originalVSurface_ratio K))) = _
  rw [originalOldVOneVarEquiv_cutRatio, originalVCompletedFromSide_X]

#print axioms originalVCompletedFromSide_C
#print axioms originalVCompletedFromSide_X
#print axioms originalOldVNativeCompletedRead_surface
#print axioms originalOldVNativeCompletedRead_cutRatio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
