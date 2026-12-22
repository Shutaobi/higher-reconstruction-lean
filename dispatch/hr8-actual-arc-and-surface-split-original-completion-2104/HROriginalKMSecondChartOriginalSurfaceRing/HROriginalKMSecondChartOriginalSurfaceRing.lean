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
variable (K : Type u) [Field K]

def originalPivotSurfaceScalar (r : Fin 5) : Surface K →+* EAt K r :=
  (oldToResidual K r).comp ((actualFirstVCutEquiv K).toRingHom.comp (vRead K))

def originalSixthSurfaceScalar : Surface K →+* OldUPrincipal K :=
  (oldUPrincipalRead K).comp ((actualFirstUCutEquiv K).toRingHom.comp (uRead K))

theorem originalPivotSurfaceScalar_Cartan (r : Fin 5) :
    (originalPivotSurfaceScalar K r).comp (originalBToSurface K) = originalResidualBScalar K r := by
  apply RingHom.ext
  intro a
  exact (congrArg (oldToResidual K r) (DFunLike.congr_fun (firstVNormalized_reads_Cartan K) a)).trans
    (DFunLike.congr_fun (originalPivot_fromOld_reads_same_Cartan K r) a)

theorem originalSixthSurfaceScalar_Cartan :
    (originalSixthSurfaceScalar K).comp (originalBToSurface K) = oldUPuBScalar K := by
  apply RingHom.ext
  intro a
  exact DFunLike.congr_fun (firstPuNormalized_reads_Cartan K) a

#print axioms originalPivotSurfaceScalar_Cartan
#print axioms originalSixthSurfaceScalar_Cartan

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
