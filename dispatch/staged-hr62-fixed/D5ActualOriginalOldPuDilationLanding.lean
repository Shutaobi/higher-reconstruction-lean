import D5ActualOriginalOldPuNativeDilationCartan
import D5ActualIndependentOldWireSixCover

/-! The same native none-chart ends in the independently glued old
scheme, with the target dilation compared on the literal Cartan leg. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalOldPuChartDilation (s : Kˣ) :
    Spec (originalSixChartRing K none) ⟶ Spec (originalSixChartRing K none) :=
  Spec.map (CommRingCat.ofHom (originalOldPuNativeDilation K s).toRingHom)

def originalOldPuChartDilationLanding (s : Kˣ) :
    Spec (originalSixChartRing K none) ⟶ independentOldRawScheme K :=
  originalOldPuChartDilation K s ≫ independentOldWireSixIncl K none

theorem originalOldPuChartDilationLanding_projection (s : Kˣ) :
    originalOldPuChartDilationLanding K s ≫ independentOldRawWireProjection K =
      Spec.map (CommRingCat.ofHom
        ((originalOldPuNativeDilation K s).toRingHom.comp (originalSixthSurfaceScalar K))) := by
  rw [originalOldPuChartDilationLanding, Category.assoc, independentOldWireSixIncl_reads]
  simp only [originalOldPuChartDilation, originalSixChartScalar,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem originalOldPuChartDilationLanding_over_WireCartan
    (i : K) (hi : i^2 = -1) (s : Kˣ) :
    (originalOldPuChartDilationLanding K s ≫ independentOldRawWireProjection K) ≫
      Spec.map (CommRingCat.ofHom (originalBToSurface K)) =
    ((independentOldWireSixIncl K none ≫ independentOldRawWireProjection K) ≫
      Spec.map (CommRingCat.ofHom (originalWireUnitDilation i hi s).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (originalBToSurface K)) := by
  rw [originalOldPuChartDilationLanding_projection, independentOldWireSixIncl_reads]
  simp only [originalSixChartScalar, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : OriginalParameters K →+* OldUPrincipal K => Spec.map (CommRingCat.ofHom f))
    (originalOldPuNativeDilation_reads_WireCartan K i hi s)

#print axioms originalOldPuChartDilationLanding
#print axioms originalOldPuChartDilationLanding_projection
#print axioms originalOldPuChartDilationLanding_over_WireCartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
