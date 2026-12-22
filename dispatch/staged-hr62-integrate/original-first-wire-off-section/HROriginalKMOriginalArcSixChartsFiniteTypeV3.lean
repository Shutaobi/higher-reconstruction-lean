import HROriginalKMOriginalArcSmoothCharts
import HROriginalKMPrincipalFiniteType

/-! The six actual pre-completion chart maps from the original
contraction target are finite type, via their same formal-disk
polynomial and principal-open descriptions. This is the finiteness
hypothesis for the regular base-change theorem at the literal
completed target, not a regularity assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular
open HROriginalKMPivotArcPolynomial HROriginalKMSixthArcPolynomial HROriginalKMPrincipalFiniteType
open HROriginalKMSixArcPairPrincipal HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
universe u

private theorem finiteType_of_iso_disk {D E F : Type u} [CommRing D] [CommRing E] [CommRing F]
    (e : E ≃+* F) (d : D →+* E) (d' : D →+* F) (h : ∀ x, e (d x) = d' x)
    (hd' : d'.FiniteType) : d.FiniteType := by
  have he : e.symm.toRingHom.comp d' = d := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, ← h x]
    exact e.symm_apply_apply (d x)
  exact he ▸ hd'.comp_surjective e.symm.surjective

variable {K : Type u} [Field K]
variable (c : K)

theorem originalArcTarget_finiteType_disk : (affineArcFromDisk c).FiniteType := by
  let f : Base K →+* Poly K := MvPolynomial.C
  let q : Poly K →+* Surface c := Ideal.Quotient.mk (equation c)
  have h : f.FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  exact RingHom.FiniteType.comp_surjective (f := f) (g := q) h hq

variable [CharZero K]
variable (K)

theorem originalNamedArcCharts_finiteType_disk (a : Option (Fin 5)) :
    (diskToFirstArcTensor c (originalSixSurfaceWhole K a)).FiniteType := by
  cases a with
  | none =>
      change (diskToFirstArcTensor c (originalSixthSurfaceScalar K)).FiniteType
      have hf : (MvPolynomial.C : Base K →+* OriginalSixthArcPolynomial K).FiniteType :=
        RingHom.finiteType_algebraMap.mpr inferInstance
      have hg : (algebraMap (OriginalSixthArcPolynomial K)
          (Localization.Away (originalSixthArcPuH K c))).FiniteType :=
        originalPrincipalLocalization_finiteType (R := OriginalSixthArcPolynomial K)
          (originalSixthArcPuH K c)
      have hc : (originalSixthArcDiskRead K c).FiniteType := by
        unfold originalSixthArcDiskRead
        change ((algebraMap (OriginalSixthArcPolynomial K) (Localization.Away (originalSixthArcPuH K c))).comp
          (MvPolynomial.C : Base K →+* OriginalSixthArcPolynomial K)).FiniteType
        exact RingHom.FiniteType.comp hg hf
      exact finiteType_of_iso_disk (originalArcSixthPolynomialEquiv K c)
        (diskToFirstArcTensor c (originalSixthSurfaceScalar K)) (originalSixthArcDiskRead K c)
        (originalArcSixthPolynomialEquiv_disk K c) hc
  | some r =>
      change (diskToFirstArcTensor c (originalPivotSurfaceScalar K r)).FiniteType
      have h : (MvPolynomial.C : Base K →+* OriginalArcSmoothPolynomial K).FiniteType :=
        RingHom.finiteType_algebraMap.mpr inferInstance
      exact finiteType_of_iso_disk (originalArcPivotPolynomialEquiv K c r) _ _
        (originalArcPivotPolynomialEquiv_disk K c r) h

theorem originalNamedArcCharts_finiteType_contraction (a : Option (Fin 5)) (i : K) (hi : i ^ 2 = -1) :
    (affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := affineArcFromDisk c)
  rw [affineTargetToFirstArc_reads_disk]
  exact originalNamedArcCharts_finiteType_disk K c a

#print axioms originalArcTarget_finiteType_disk
#print axioms originalNamedArcCharts_finiteType_disk
#print axioms originalNamedArcCharts_finiteType_contraction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
