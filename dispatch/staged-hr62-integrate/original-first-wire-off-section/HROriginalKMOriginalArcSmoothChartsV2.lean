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

#print axioms originalArcSmoothChartIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
