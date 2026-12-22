import HROriginalKMOriginalArcPivotPolynomial
import HROriginalKMOriginalArcSixthDomain
import HROriginalKMSixArcPairPrincipal

/-! The literal disk maps in all six actual original first-arc charts
are injective: five exact polynomial coefficient inclusions, and
one actual principal localization of such a coefficient inclusion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMPivotArcPolynomial HROriginalKMSixthArcPolynomial
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMOriginalWireArcScalarSquare
universe u
variable {K : Type u} [Field K]

private theorem originalArcFreeDiskC_injective :
    Function.Injective (MvPolynomial.C : Base K →+* MvPolynomial Bool (Base K)) := by
  intro a b h
  let ev : MvPolynomial Bool (Base K) →+* Base K :=
    MvPolynomial.eval₂Hom (RingHom.id (Base K)) (fun _ : Bool => 0)
  have e := congrArg ev h
  change MvPolynomial.eval₂Hom (RingHom.id (Base K)) (fun _ : Bool => 0) (MvPolynomial.C a) =
    MvPolynomial.eval₂Hom (RingHom.id (Base K)) (fun _ : Bool => 0) (MvPolynomial.C b) at e
  simpa only [MvPolynomial.eval₂Hom_C, RingHom.id_apply] using e

variable [CharZero K]

theorem originalSixArc_disk_injective (c : K) (a : Option (Fin 5)) :
    Function.Injective (diskToFirstArcTensor c (originalSixSurfaceWhole K a)) := by
  cases a with
  | none =>
      have hp : Submonoid.powers (originalSixthArcPuH K c) ≤ nonZeroDivisors (OriginalSixthArcPolynomial K) := by
        rintro _ ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (originalSixthArcPuH_nonzero K c))
      have hloc : Function.Injective (algebraMap (OriginalSixthArcPolynomial K)
          (OriginalSixthArcPolynomialOpen K c)) :=
        IsLocalization.injective (OriginalSixthArcPolynomialOpen K c) hp
      intro x y h
      apply originalArcFreeDiskC_injective (K := K)
      apply hloc
      change originalSixthArcDiskRead K c x = originalSixthArcDiskRead K c y
      exact (originalArcSixthPolynomialEquiv_disk K c x).symm.trans
        ((congrArg (originalArcSixthPolynomialEquiv K c) h).trans (originalArcSixthPolynomialEquiv_disk K c y))
  | some r =>
      intro x y h
      apply originalArcFreeDiskC_injective (K := K)
      exact (originalArcPivotPolynomialEquiv_disk K c r x).symm.trans
        ((congrArg (originalArcPivotPolynomialEquiv K c r) h).trans (originalArcPivotPolynomialEquiv_disk K c r y))

theorem originalSixArc_surfaceTime_ne_zero (c i : K) (hi : i ^ 2 = -1) (a : Option (Fin 5)) :
    affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi
      (affineArcFromDisk c (PowerSeries.X : Base K)) ≠ 0 := by
  let e := diskToFirstArcTensor c (originalSixSurfaceWhole K a)
  have read : affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi
      (affineArcFromDisk c (PowerSeries.X : Base K)) = e (PowerSeries.X : Base K) :=
    DFunLike.congr_fun (affineTargetToFirstArc_reads_disk c (originalSixSurfaceWhole K a) i hi)
      (PowerSeries.X : Base K)
  intro h
  have h' := read.symm.trans (h.trans (map_zero e).symm)
  exact PowerSeries.X_ne_zero ((originalSixArc_disk_injective c a) h')

#print axioms originalSixArc_disk_injective
#print axioms originalSixArc_surfaceTime_ne_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
