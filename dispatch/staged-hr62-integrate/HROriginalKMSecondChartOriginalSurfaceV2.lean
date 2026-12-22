import HROriginalKMSecondChartOriginalSurfaceRing

/-!
The literal native chart projections to the original affine
contraction surface.  Keep the Spec map composition lemma over
abstract rings, separate from specializing the original quotients.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface

open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement
open HROriginalSecondToFirst HROriginalSecondPivotSpec HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase
universe u
variable (K : Type u) [Field K]

attribute [local instance] uLeg_open vLeg_open

private theorem spec_three_shape {A B C D : CommRingCat.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) :
    (Spec.map c ≫ Spec.map b) ≫ Spec.map a = Spec.map (a ≫ b ≫ c) := by
  simp only [← Spec.map_comp]

theorem originalPivot_reads_actual_surface (r : Fin 5) :
    chartToFirst K (some r) ≫ toOriginalHypersurface K =
      Spec.map (CommRingCat.ofHom (originalPivotSurfaceScalar K r)) := by
  calc
    _ = (pivotToV K r ≫ (oldVCutIso K).hom) ≫
        (includeChart (uLeg K) (vLeg K) true ≫ toOriginalHypersurface K) := by
      simp only [chartToFirst, vIntoWire, Category.assoc]
    _ = _ := by
      rw [projection_on_v]
      exact spec_three_shape (CommRingCat.ofHom (vRead K))
        (actualFirstVCutEquiv K).toCommRingCatIso.hom (CommRingCat.ofHom (oldToResidual K r))

theorem originalSixth_reads_actual_surface :
    chartToFirst K none ≫ toOriginalHypersurface K =
      Spec.map (CommRingCat.ofHom (originalSixthSurfaceScalar K)) := by
  calc
    _ = (puIntoOldU K ≫ (uCutIso K).hom) ≫
        (includeChart (uLeg K) (vLeg K) false ≫ toOriginalHypersurface K) := by
      simp only [chartToFirst, puIntoWire, Category.assoc]
    _ = _ := by
      rw [projection_on_u]
      exact spec_three_shape (CommRingCat.ofHom (uRead K))
        (actualFirstUCutEquiv K).toCommRingCatIso.hom (CommRingCat.ofHom (oldUPrincipalRead K))

#print axioms originalPivotSurfaceScalar_Cartan
#print axioms originalSixthSurfaceScalar_Cartan
#print axioms originalPivot_reads_actual_surface
#print axioms originalSixth_reads_actual_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
