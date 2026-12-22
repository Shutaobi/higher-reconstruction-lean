import HROriginalKMActualCompletedTargetJacobianAxis
import HROriginalKMActualCompletedChartRegularityBoundary

/-! The actual constant-in-x,y,z copy of K[[t]] in the original
completed contraction target. Its left inverse is the verified
geometric axis; the scalar agrees with the original affine
construction and the original t parameter, not another K[[t]] action. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalD5TargetDiskRead : Base K →+* Local.BaseRing c :=
  (actualD5TargetQuotient c).comp Section.axis.toRingHom

theorem originalD5TargetDiskRead_morphism :
    originalD5TargetDiskRead c = (morphism c).comp (originalExactAffineDiskScalar c) := by
  apply RingHom.ext
  intro b
  exact (morphism_disk c b).symm

theorem originalD5TargetDiskRead_axis_leftInverse :
    Function.LeftInverse (actualD5TargetAxisRead c) (originalD5TargetDiskRead c) := by
  intro b
  exact (actualD5TargetAxisRead_mk c (Section.axis b)).trans (Section.on_axis c b)

theorem originalD5TargetDiskRead_injective : Function.Injective (originalD5TargetDiskRead c) :=
  (originalD5TargetDiskRead_axis_leftInverse c).injective

omit [CharZero K] in
theorem originalD5TargetDiskRead_t :
    originalD5TargetDiskRead c PowerSeries.X =
      actualD5TargetQuotient c (MvPowerSeries.X V.t) := by
  change actualD5TargetQuotient c (Section.axis PowerSeries.X) = _
  rw [Section.axis_X]

#print axioms originalD5TargetDiskRead_morphism
#print axioms originalD5TargetDiskRead_axis_leftInverse
#print axioms originalD5TargetDiskRead_injective
#print axioms originalD5TargetDiskRead_t
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
