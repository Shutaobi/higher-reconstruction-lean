import D5ActualOriginalChartFibreNative
import HROriginalKMOriginalFieldFibreOverWire
import HROriginalKMPrincipalRingScheme

/-! The literal affine closed-fibre chart reads each original old
coordinate by the same two successively chosen pullback projections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMOriginalArcNativeSquares HROriginalKMPrincipalRingScheme
universe u
variable {K E F : Type u} [Field K] [CharZero K] [CommRing E] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

theorem actualOriginalFieldFibre_completed_reads_arc :
    originalChartFieldFibre_toCompleted c q i hi ρ ≫ exactSpecMap (firstArcToSecondArcTensor c q i hi) =
      exactSpecMap (originalChartFieldFibre_arc c q i hi ρ) :=
  (originalChart_completion_native_pullback c q i hi).lift_fst _ _ _

theorem actualOriginalFieldFibre_completed_reads_old :
    originalChartFieldFibre_toCompleted c q i hi ρ ≫ exactSpecMap (firstArcToSecondArcTensor c q i hi) ≫
      exactSpecMap (chartToFirstArcTensor c q) = exactSpecMap (originalChartFieldFibre_oldWireRead c q i hi ρ) := by
  rw [← Category.assoc, actualOriginalFieldFibre_completed_reads_arc]
  simp only [originalChartFieldFibre_oldWireRead, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

#print axioms actualOriginalFieldFibre_completed_reads_arc
#print axioms actualOriginalFieldFibre_completed_reads_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
end
