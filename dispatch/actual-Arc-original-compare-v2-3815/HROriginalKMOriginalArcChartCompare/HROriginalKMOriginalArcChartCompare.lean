import HROriginalKMOriginalArcTensorPushouts
import HROriginalKMNativeFreePolynomialBaseChange
import D5GeoKMOriginalPushoutDiagramIso

/-! Compare the actual first arc chart with another presentation of
the same ring pushout, allowing a specified isomorphism of the old
chart. The actual formal disk leg and old graph leg are both read. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcChartCompare
open GenericDoubleRoot Weyl Singular
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
open HigherReconstruction.D5Contact.HROriginalPushoutDiagramIso
universe u
variable {K E E' N : Type u} [Field K] [CommRing E] [CommRing E'] [CommRing N]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (b : OriginalParameters K →+* E') (e : E ≃+* E')
variable (he : e.toRingHom.comp (q.comp (originalBToSurface K)) = b)
variable (μ : Base K →+* N) (ν : E' →+* N)
variable (P : IsPushout (CommRingCat.ofHom (parameter c)) (CommRingCat.ofHom b)
  (CommRingCat.ofHom μ) (CommRingCat.ofHom ν))

include he in
private theorem arcComparedSpan_square :
    CommRingCat.ofHom (q.comp (originalBToSurface K)) ≫ e.toCommRingCatIso.hom =
      (Iso.refl (CommRingCat.of (OriginalParameters K))).hom ≫ CommRingCat.ofHom b := by
  simpa only [Iso.refl_hom, Category.id_comp] using
    (CommRingCat.hom_ext he : CommRingCat.ofHom (q.comp (originalBToSurface K)) ≫
      e.toCommRingCatIso.hom = CommRingCat.ofHom b)

def originalArcComparedRingIso : CommRingCat.of (firstArcTensor c q) ≅ CommRingCat.of N :=
  originalPushoutDiagramIso (originalChart_arc_ring_pushout c q) P
    (Iso.refl _) (Iso.refl _) e.toCommRingCatIso
    ((Category.comp_id _).trans (Category.id_comp _).symm) (arcComparedSpan_square q b e he)

def originalArcComparedRingEquiv : firstArcTensor c q ≃+* N :=
  (originalArcComparedRingIso c q b e he μ ν P).commRingCatIsoToRingEquiv

theorem originalArcComparedRingEquiv_disk (t : Base K) :
    originalArcComparedRingEquiv c q b e he μ ν P (diskToFirstArcTensor c q t) = μ t := by
  have h := originalPushoutDiagramIso_left (originalChart_arc_ring_pushout c q) P
    (Iso.refl _) (Iso.refl _) e.toCommRingCatIso
    ((Category.comp_id _).trans (Category.id_comp _).symm) (arcComparedSpan_square q b e he)
  exact congrArg (fun m : CommRingCat.of (Base K) ⟶ CommRingCat.of N => m.hom t) h

theorem originalArcComparedRingEquiv_old (z : E) :
    originalArcComparedRingEquiv c q b e he μ ν P (chartToFirstArcTensor c q z) = ν (e z) := by
  have h := originalPushoutDiagramIso_right (originalChart_arc_ring_pushout c q) P
    (Iso.refl _) (Iso.refl _) e.toCommRingCatIso
    ((Category.comp_id _).trans (Category.id_comp _).symm) (arcComparedSpan_square q b e he)
  exact congrArg (fun m : CommRingCat.of E ⟶ CommRingCat.of N => m.hom z) h

#print axioms originalArcComparedRingEquiv
#print axioms originalArcComparedRingEquiv_disk
#print axioms originalArcComparedRingEquiv_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcChartCompare
