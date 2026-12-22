import HROriginalKMOriginalCartanBase
import HROriginalKMSecondToFirst
import D5ActualKMUniversalResidualBaseFlat

/-!
The original second chart maps to the *same* marked parameter ring
as the first original graph. This matches the precise scalar maps
used to prove B-flatness; no native arc or completion is inferred.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSecondCartanBase

open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondPivotSpec
open HROriginalSecondToFirst HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalPivot_fromOld_reads_same_Cartan (r : Fin 5) :
    (oldToResidual K r).comp (originalBToOldV K) = originalResidualBScalar K r := by
  apply RingHom.ext
  intro a
  change oldToResidual K r (oldVCoeff K ((MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom a)) =
    eAtCoeff K r ((MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom a)
  exact oldToResidual_C K r _

theorem originalVChart_reads_same_Cartan (r : Fin 5) :
    chartToFirst K (some r) ≫ firstWireToCartan K = Spec.map (CommRingCat.ofHom (originalResidualBScalar K r)) := by
  simp only [chartToFirst, firstWireToCartan, Category.assoc, vIntoWire, projection_on_v]
  simp only [oldVCutIso, pivotToV, vProjection, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    firstVNormalized_reads_Cartan, originalPivot_fromOld_reads_same_Cartan]

theorem originalSixthChart_reads_same_Cartan :
    chartToFirst K none ≫ firstWireToCartan K = Spec.map (CommRingCat.ofHom (oldUPuBScalar K)) :=
  firstWirePu_reads_Cartan K

#print axioms originalPivot_fromOld_reads_same_Cartan
#print axioms originalVChart_reads_same_Cartan
#print axioms originalSixthChart_reads_same_Cartan

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSecondCartanBase
