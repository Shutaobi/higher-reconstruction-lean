import HROriginalKMSecondCartanBase

/-!
Both actual classes of second charts have their own literal algebra
over the original raw wire hypersurface, and the structure arrow is
the same native first-contraction projection already built. The
Cartan restriction agrees with the exact original flat B-model.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface

open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement
open HROriginalSecondToFirst HROriginalSecondPivotSpec HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalPivotSurfaceScalar (r : Fin 5) : Surface K →+* EAt K r :=
  (oldToResidual K r).comp ((actualFirstVCutEquiv K).toRingHom.comp (vRead K))

def originalSixthSurfaceScalar : Surface K →+* OldUPrincipal K :=
  (oldUPrincipalRead K).comp ((actualFirstUCutEquiv K).toRingHom.comp (uRead K))

theorem originalPivotSurfaceScalar_Cartan (r : Fin 5) :
    (originalPivotSurfaceScalar K r).comp (originalBToSurface K) = originalResidualBScalar K r := by
  simp only [originalPivotSurfaceScalar, RingHom.comp_assoc, firstVNormalized_reads_Cartan,
    originalPivot_fromOld_reads_same_Cartan]

theorem originalSixthSurfaceScalar_Cartan :
    (originalSixthSurfaceScalar K).comp (originalBToSurface K) = oldUPuBScalar K := by
  simp only [originalSixthSurfaceScalar, RingHom.comp_assoc, firstPuNormalized_reads_Cartan]

theorem originalPivot_reads_actual_surface (r : Fin 5) :
    chartToFirst K (some r) ≫ toOriginalHypersurface K =
      Spec.map (CommRingCat.ofHom (originalPivotSurfaceScalar K r)) := by
  simp only [chartToFirst, vIntoWire, Category.assoc, projection_on_v]
  simp only [pivotToV, oldVCutIso, vProjection, originalPivotSurfaceScalar,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem originalSixth_reads_actual_surface :
    chartToFirst K none ≫ toOriginalHypersurface K =
      Spec.map (CommRingCat.ofHom (originalSixthSurfaceScalar K)) := by
  simp only [chartToFirst, puIntoWire, Category.assoc, projection_on_u]
  simp only [puIntoOldU, uCutIso, uProjection, originalSixthSurfaceScalar,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

#print axioms originalPivotSurfaceScalar_Cartan
#print axioms originalSixthSurfaceScalar_Cartan
#print axioms originalPivot_reads_actual_surface
#print axioms originalSixth_reads_actual_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
