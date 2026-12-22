import D5ActualOriginalChartFibreRing
import HROriginalKMOriginalArcNativeSquares

/-! The affine chart of the actual completed fibre is the literal
field tensor over the same precompletion contraction. Cancel the
verified completion pullback square, not a nominal scalar diagram. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMNativeSpecPushout HROriginalKMOriginalArcNativeSquares
universe u
variable {K E F : Type u} [Field K] [CharZero K] [CommRing E] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

theorem originalChartFieldFibre_arc_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (originalChartFieldFibre_arc c q i hi ρ)))
      (Spec.map (CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi ρ)))
      (Spec.map (CommRingCat.ofHom (affineTargetToFirstArc c q i hi)))
      (Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (morphism c))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact nativeSpec_of_ring_pushout (originalChartFieldFibre_isPushout c q i hi ρ)

def originalChartFieldFibre_toCompleted :
    Spec (CommRingCat.of (originalChartFieldFibreRing c q i hi ρ)) ⟶
      Spec (CommRingCat.of (secondCompletedArcTensor c q i hi)) := by
  let outer := originalChartFieldFibre_arc_isPullback c q i hi ρ
  let right := originalChart_completion_native_pullback c q i hi
  exact right.lift (Spec.map (CommRingCat.ofHom (originalChartFieldFibre_arc c q i hi ρ)))
    (Spec.map (CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi ρ)) ≫
      Spec.map (CommRingCat.ofHom ρ))
    (by rw [outer.w, Category.assoc])

theorem originalChartFieldFibre_completed_isPullback :
    IsPullback (originalChartFieldFibre_toCompleted c q i hi ρ)
      (Spec.map (CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi ρ)))
      (Spec.map (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi)))
      (Spec.map (CommRingCat.ofHom ρ)) :=
  (originalChartFieldFibre_arc_isPullback c q i hi ρ).of_right'
    (originalChart_completion_native_pullback c q i hi)

#print axioms originalChartFieldFibre_arc_isPullback
#print axioms originalChartFieldFibre_completed_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
end
