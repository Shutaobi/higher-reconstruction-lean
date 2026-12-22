import HROriginalKMOriginalArcSmoothCharts

/-! Read the same six polynomial/open chart isomorphisms on the
exact formal-disk arrow. The Spec composition is proved generically
on three fixed ring objects before the dependent atlas indices. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular UniversalResidual
open HROriginalKMPivotArcPolynomial HROriginalKMSixthArcPolynomial
open HROriginalKMSixArcToDisk HROriginalKMSixArcGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMPrincipalRingScheme HROriginalSecondChartOriginalSurface HROriginalKMOriginalArcChartCompletedRings
universe u

private theorem exactSpecRingEquiv_comp_disk {D A B : Type u} [CommRing D] [CommRing A] [CommRing B]
    (e : A ≃+* B) (f : D →+* A) (g : D →+* B) (h : e.toRingHom.comp f = g) :
    (exactSpecRingEquiv e).hom ≫ exactSpecMap f = Spec.map (CommRingCat.ofHom g) := by
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom f) =
    Spec.map (CommRingCat.ofHom g)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

variable (K : Type u) [Field K] [CharZero K] (c : K)

local instance sixthArcDiskCommRing : CommRing (firstArcTensor c (originalSixthSurfaceScalar K)) :=
  firstArcTensor_commRing c (originalSixthSurfaceScalar K)

local instance pivotArcDiskCommRing (r : Fin 5) : CommRing (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
  firstArcTensor_commRing c (originalPivotSurfaceScalar K r)

private theorem originalArcSmoothChartIso_disk_none :
    (originalArcSmoothChartIso K c none).hom ≫ originalSixArcChartToDisk K c none =
      Spec.map (originalArcSmoothChartDiskRead K c none) :=
  exactSpecRingEquiv_comp_disk (originalArcSixthPolynomialEquiv K c)
    (diskToFirstArcTensor c (originalSixthSurfaceScalar K)) (originalSixthArcDiskRead K c)
    (RingHom.ext (originalArcSixthPolynomialEquiv_disk K c))

private theorem originalArcSmoothChartIso_disk_some (r : Fin 5) :
    (originalArcSmoothChartIso K c (some r)).hom ≫ originalSixArcChartToDisk K c (some r) =
      Spec.map (originalArcSmoothChartDiskRead K c (some r)) :=
  exactSpecRingEquiv_comp_disk (originalArcPivotPolynomialEquiv K c r)
    (diskToFirstArcTensor c (originalPivotSurfaceScalar K r))
    (MvPolynomial.C : Base K →+* OriginalArcSmoothPolynomial K)
    (RingHom.ext (originalArcPivotPolynomialEquiv_disk K c r))

theorem originalArcSmoothChartIso_disk : ∀ a : Option (Fin 5),
    (originalArcSmoothChartIso K c a).hom ≫ originalSixArcChartToDisk K c a =
      Spec.map (originalArcSmoothChartDiskRead K c a)
  | none => originalArcSmoothChartIso_disk_none K c
  | some r => originalArcSmoothChartIso_disk_some K c r

#print axioms originalArcSmoothChartIso_disk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
