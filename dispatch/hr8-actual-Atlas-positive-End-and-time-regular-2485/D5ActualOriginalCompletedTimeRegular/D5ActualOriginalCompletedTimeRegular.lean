import D5ActualDiskTimeRegularTwoStages
import HROriginalKMOriginalArcChartCompletedRings
import HigherReconstruction.D5GeoCompletedChartCoordinates
import HigherReconstruction.HAMod

/-! The disk nonzero-divisor is the exact time coordinate of the
manuscript's completed contraction, on the same two-tensor terms
that enter the marked column comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular Cech
open HROriginalKMOriginalArcChartCompletedRings
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem actualOriginalCompletedTime_reads_disk (c : K) :
    morphism c (algebraMap (Base K) (Surface c) (PowerSeries.X : Base K)) = Local.time c := by
  change morphism c (Ideal.Quotient.mk (equation c) (MvPolynomial.C (PowerSeries.X : Base K))) = _
  simp only [morphism_disk, Section.axis_X, Local.time]

theorem actualOriginalCompletedTime_regular_on_term
    (c : K) {B N : Type u} [CommRing B] [Algebra B (Base K)] [AddCommGroup N] [Module B N]
    [Module.Flat B N] [Module (Surface c) (Base K ⊗[B] N)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[B] N)]
    (flat : letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      Module.Flat (Surface c) (Local.BaseRing c)) :
    letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
    Time.Regular (Local.time c) (Local.BaseRing c ⊗[Surface c] (Base K ⊗[B] N)) := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Module.Flat (Surface c) (Local.BaseRing c) := flat
  have ht : Function.Injective (fun a : Base K => (PowerSeries.X : Base K) * a) :=
    fun _ _ h => mul_left_cancel₀ PowerSeries.X_ne_zero h
  have h := nativeActualDiskScalar_injective_after_contractionCompletion
    (B:=B) (D:=Surface c) (R:=Local.BaseRing c) (N:=N) (PowerSeries.X : Base K) ht
  change Function.Injective (fun x : Local.BaseRing c ⊗[Surface c] (Base K ⊗[B] N) =>
    morphism c (algebraMap (Base K) (Surface c) (PowerSeries.X : Base K)) • x) at h
  rw [actualOriginalCompletedTime_reads_disk c] at h
  exact h

#print axioms actualOriginalCompletedTime_reads_disk
#print axioms actualOriginalCompletedTime_regular_on_term
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
