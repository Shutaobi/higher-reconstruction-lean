import HROriginalKMOriginalArcPivotPolynomial
import HROriginalKMOriginalArcSixthPolynomial
import HROriginalKMSixArcToDisk

/-! The six actual affine arc charts, presented over the exact formal disk.
Five are the whole two-dimensional affine space and the sixth is
the specified principal open in it. Equality of the disk arrows is
part of the comparison. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular
open HROriginalKMPivotArcPolynomial HROriginalKMSixthArcPolynomial
open HROriginalKMSixArcToDisk HROriginalKMSixArcGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMPrincipalRingScheme HROriginalSecondChartOriginalSurface HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)

def originalArcSmoothChartRing : Option (Fin 5) → CommRingCat.{u}
  | none => CommRingCat.of (OriginalSixthArcPolynomialOpen K c)
  | some _ => CommRingCat.of (OriginalArcSmoothPolynomial K)

def originalArcSmoothChartDiskRead : (a : Option (Fin 5)) →
    CommRingCat.of (Base K) ⟶ originalArcSmoothChartRing K c a
  | none => CommRingCat.ofHom (originalSixthArcDiskRead K c)
  | some _ => CommRingCat.ofHom (MvPolynomial.C : Base K →+* OriginalArcSmoothPolynomial K)

def originalArcSmoothChartIso : (a : Option (Fin 5)) →
    Spec (originalArcSmoothChartRing K c a) ≅ arcSixChart K c a
  | none => exactSpecRingEquiv (originalArcSixthPolynomialEquiv K c)
  | some r => exactSpecRingEquiv (originalArcPivotPolynomialEquiv K c r)

theorem originalArcSmoothChartIso_disk (a : Option (Fin 5)) :
    (originalArcSmoothChartIso K c a).hom ≫ originalSixArcChartToDisk K c a =
      Spec.map (originalArcSmoothChartDiskRead K c a) := by
  cases a with
  | none =>
      have h : (originalArcSixthPolynomialEquiv K c).toRingHom.comp
          (diskToFirstArcTensor c (originalSixthSurfaceScalar K)) = originalSixthArcDiskRead K c :=
        RingHom.ext (originalArcSixthPolynomialEquiv_disk K c)
      change exactSpecMap (originalArcSixthPolynomialEquiv K c).toRingHom ≫
        exactSpecMap (diskToFirstArcTensor c (originalSixthSurfaceScalar K)) =
          exactSpecMap (originalSixthArcDiskRead K c)
      simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  | some r =>
      have h : (originalArcPivotPolynomialEquiv K c r).toRingHom.comp
          (diskToFirstArcTensor c (originalPivotSurfaceScalar K r)) = MvPolynomial.C :=
        RingHom.ext (originalArcPivotPolynomialEquiv_disk K c r)
      change exactSpecMap (originalArcPivotPolynomialEquiv K c r).toRingHom ≫
        exactSpecMap (diskToFirstArcTensor c (originalPivotSurfaceScalar K r)) =
          exactSpecMap (MvPolynomial.C : Base K →+* OriginalArcSmoothPolynomial K)
      simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

#print axioms originalArcSmoothChartIso
#print axioms originalArcSmoothChartIso_disk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
