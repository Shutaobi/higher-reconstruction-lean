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

local instance actualArcDiskCommRing (a : Option (Fin 5)) :
    CommRing (firstArcTensor c (originalSixSurfaceWhole K a)) :=
  firstArcTensor_commRing c (originalSixSurfaceWhole K a)

private def originalArcSmoothChartRingEquiv : (a : Option (Fin 5)) →
    firstArcTensor c (originalSixSurfaceWhole K a) ≃+* originalArcSmoothChartRing K c a
  | none => originalArcSixthPolynomialEquiv K c
  | some r => originalArcPivotPolynomialEquiv K c r

private theorem originalArcSmoothChartIso_eq_exactSpec (a : Option (Fin 5)) :
    originalArcSmoothChartIso K c a = exactSpecRingEquiv (originalArcSmoothChartRingEquiv K c a) := by
  cases a with
  | none => rfl
  | some r => rfl

private theorem originalArcSmoothChartRingEquiv_disk : ∀ (a : Option (Fin 5)) (t : Base K),
    originalArcSmoothChartRingEquiv K c a (diskToFirstArcTensor c (originalSixSurfaceWhole K a) t) =
      (originalArcSmoothChartDiskRead K c a).hom t
  | none, t => originalArcSixthPolynomialEquiv_disk K c t
  | some r, t => originalArcPivotPolynomialEquiv_disk K c r t

theorem originalArcSmoothChartIso_disk (a : Option (Fin 5)) :
    (originalArcSmoothChartIso K c a).hom ≫ originalSixArcChartToDisk K c a =
      Spec.map (originalArcSmoothChartDiskRead K c a) := by
  rw [originalArcSmoothChartIso_eq_exactSpec]
  exact exactSpecRingEquiv_comp_disk (originalArcSmoothChartRingEquiv K c a)
    (diskToFirstArcTensor c (originalSixSurfaceWhole K a)) (originalArcSmoothChartDiskRead K c a).hom
    (RingHom.ext (originalArcSmoothChartRingEquiv_disk K c a))

#print axioms originalArcSmoothChartIso_disk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
