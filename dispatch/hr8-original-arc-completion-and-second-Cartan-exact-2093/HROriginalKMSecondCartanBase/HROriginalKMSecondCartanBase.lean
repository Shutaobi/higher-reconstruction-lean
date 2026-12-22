import HROriginalKMOriginalCartanBase
import HROriginalKMSecondToFirst
import D5ActualKMUniversalResidualBaseFlat

/-!
The original second chart maps to the *same* marked parameter ring
as the first original graph. This matches the precise scalar maps
used to prove B-flatness; no native arc or completion is inferred.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSecondCartanBase

open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondPivotSpec
open HROriginalSecondToFirst HROriginalKMOriginalCartanBase
attribute [local instance] uLeg_open vLeg_open

universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem originalPivot_fromOld_reads_same_Cartan (r : Fin 5) :
    (oldToResidual K r).comp (originalBToOldV K) = originalResidualBScalar K r := by
  apply RingHom.ext
  intro a
  change oldToResidual K r (oldVCoeff K ((MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom a)) =
    eAtCoeff K r ((MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom a)
  exact oldToResidual_C K r _

omit [CharZero K] in
theorem originalVChart_reads_same_Cartan (r : Fin 5) :
    chartToFirst K (some r) ≫ firstWireToCartan K = Spec.map (CommRingCat.ofHom (originalResidualBScalar K r)) := by
  have hRing :
      (CommRingCat.ofHom (originalBToSurface K) ≫ CommRingCat.ofHom (vRead K)) ≫
          ((actualFirstVCutEquiv K).toCommRingCatIso.hom ≫ CommRingCat.ofHom (oldToResidual K r)) =
        CommRingCat.ofHom (originalResidualBScalar K r) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change oldToResidual K r ((actualFirstVCutEquiv K) (vRead K (originalBToSurface K a))) =
      originalResidualBScalar K r a
    exact (congrArg (oldToResidual K r) (DFunLike.congr_fun (firstVNormalized_reads_Cartan K) a)).trans
      (DFunLike.congr_fun (originalPivot_fromOld_reads_same_Cartan K r) a)
  calc
    _ = (pivotToV K r ≫ (oldVCutIso K).hom) ≫
        (includeChart (uLeg K) (vLeg K) true ≫ toOriginalHypersurface K) ≫
          Spec.map (CommRingCat.ofHom (originalBToSurface K)) := by
      simp only [chartToFirst, firstWireToCartan, vIntoWire, Category.assoc]
    _ = _ := by
      rw [projection_on_v]
      simp only [pivotToV, oldVCutIso, vProjection, ← Spec.map_comp]
      exact congrArg (fun f => Spec.map f) hRing

omit [CharZero K] in
theorem originalSixthChart_reads_same_Cartan :
    chartToFirst K none ≫ firstWireToCartan K = Spec.map (CommRingCat.ofHom (oldUPuBScalar K)) :=
  firstWirePu_reads_Cartan K

#print axioms originalPivot_fromOld_reads_same_Cartan
#print axioms originalVChart_reads_same_Cartan
#print axioms originalSixthChart_reads_same_Cartan

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSecondCartanBase
