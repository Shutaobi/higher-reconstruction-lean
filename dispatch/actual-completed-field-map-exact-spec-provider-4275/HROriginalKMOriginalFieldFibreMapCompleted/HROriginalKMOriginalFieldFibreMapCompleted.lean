import HROriginalKMOriginalFieldFibreMapArc
import D5ActualOriginalChartFibreNative
import HROriginalKMPrincipalRingScheme

/-! Both completed projections of the actual field map agree with
the existing Scheme lifts. This fixes the complete naturality
needed to identify the actual pair rings inside the global fibre. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular HROriginalKMPrincipalRingScheme
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMOriginalArcNativeSquares
universe u
variable {K E E' F : Type u} [Field K] [CharZero K] [CommRing E] [CommRing E'] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E')
variable (a : E →+* E') (ha : a.comp q = q')
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

theorem originalChartFieldFibre_toCompleted_reads_arc :
    originalChartFieldFibre_toCompleted c q i hi ρ ≫ exactSpecMap (firstArcToSecondArcTensor c q i hi) =
      exactSpecMap (originalChartFieldFibre_arc c q i hi ρ) :=
  (originalChart_completion_native_pullback c q i hi).lift_fst _ _ _

theorem originalChartFieldFibre_toCompleted_reads_target :
    originalChartFieldFibre_toCompleted c q i hi ρ ≫ exactSpecMap (completedTargetToSecondArcTensor c q i hi) =
      exactSpecMap (originalChartFieldFibre_scalar c q i hi ρ) ≫ exactSpecMap ρ :=
  (originalChartFieldFibre_completed_isPullback c q i hi ρ).w

theorem originalChartFieldFibreMap_toCompleted :
    exactSpecMap (originalChartFieldFibreMap c q q' a ha i hi ρ) ≫ originalChartFieldFibre_toCompleted c q i hi ρ =
      originalChartFieldFibre_toCompleted c q' i hi ρ ≫ exactSpecMap (originalChart_secondArcMap c q q' a ha i hi) := by
  let s := originalChartFieldFibreMap c q q' a ha i hi ρ
  let b := originalChart_firstArcMap c q q' a ha
  let d := originalChart_secondArcMap c q q' a ha i hi
  have h₁ : d.comp (firstArcToSecondArcTensor c q i hi) = (firstArcToSecondArcTensor c q' i hi).comp b :=
    RingHom.ext (originalChart_secondArcMap_reads_first_chart c q q' a ha i hi)
  have h₂ : d.comp (completedTargetToSecondArcTensor c q i hi) = completedTargetToSecondArcTensor c q' i hi :=
    RingHom.ext (originalChart_secondArcMap_reads_completed_target c q q' a ha i hi)
  have h₃ : s.comp (originalChartFieldFibre_arc c q i hi ρ) =
      (originalChartFieldFibre_arc c q' i hi ρ).comp b :=
    originalChartFieldFibreMap_arc c q q' a ha i hi ρ
  have h₄ : s.comp (originalChartFieldFibre_scalar c q i hi ρ) = originalChartFieldFibre_scalar c q' i hi ρ :=
    RingHom.ext (originalChartFieldFibreMap_scalar c q q' a ha i hi ρ)
  change exactSpecMap s ≫ originalChartFieldFibre_toCompleted c q i hi ρ =
    originalChartFieldFibre_toCompleted c q' i hi ρ ≫ exactSpecMap d
  apply (originalChart_completion_native_pullback c q i hi).hom_ext
  · change (exactSpecMap s ≫ originalChartFieldFibre_toCompleted c q i hi ρ) ≫
      exactSpecMap (firstArcToSecondArcTensor c q i hi) =
      (originalChartFieldFibre_toCompleted c q' i hi ρ ≫ exactSpecMap d) ≫
        exactSpecMap (firstArcToSecondArcTensor c q i hi)
    have hs : exactSpecMap d ≫ exactSpecMap (firstArcToSecondArcTensor c q i hi) =
        exactSpecMap (firstArcToSecondArcTensor c q' i hi) ≫ exactSpecMap b := by
      simpa only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
        congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h₁
    rw [Category.assoc, Category.assoc, originalChartFieldFibre_toCompleted_reads_arc, hs, ← Category.assoc,
      originalChartFieldFibre_toCompleted_reads_arc]
    simpa only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h₃
  · change (exactSpecMap s ≫ originalChartFieldFibre_toCompleted c q i hi ρ) ≫
      exactSpecMap (completedTargetToSecondArcTensor c q i hi) =
      (originalChartFieldFibre_toCompleted c q' i hi ρ ≫ exactSpecMap d) ≫
        exactSpecMap (completedTargetToSecondArcTensor c q i hi)
    have hs : exactSpecMap d ≫ exactSpecMap (completedTargetToSecondArcTensor c q i hi) =
        exactSpecMap (completedTargetToSecondArcTensor c q' i hi) := by
      simpa only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
        congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h₂
    have ht : exactSpecMap s ≫ exactSpecMap (originalChartFieldFibre_scalar c q i hi ρ) =
        exactSpecMap (originalChartFieldFibre_scalar c q' i hi ρ) := by
      simpa only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
        congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h₄
    rw [Category.assoc, Category.assoc, originalChartFieldFibre_toCompleted_reads_target, hs,
      originalChartFieldFibre_toCompleted_reads_target, ← Category.assoc, ht]

#print axioms originalChartFieldFibre_toCompleted_reads_arc
#print axioms originalChartFieldFibre_toCompleted_reads_target
#print axioms originalChartFieldFibreMap_toCompleted
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
