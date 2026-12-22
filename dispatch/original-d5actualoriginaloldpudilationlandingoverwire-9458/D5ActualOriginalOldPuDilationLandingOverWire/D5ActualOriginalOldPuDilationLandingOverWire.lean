import D5ActualOriginalOldPuDilationLanding
import D5ActualOriginalOldPuDilationOverWire

/-! The actual old none-chart landing commutes with the true Wire
dilation, not only with its further map to the Cartan. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalOldPuChartDilationLanding_over_Wire (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalOldPuChartDilationLanding K s ≫ independentOldRawWireProjection K =
    (independentOldWireSixIncl K none ≫ independentOldRawWireProjection K) ≫
      Spec.map (CommRingCat.ofHom (originalWireUnitDilation i hi s).toRingHom) := by
  rw [originalOldPuChartDilationLanding_projection, independentOldWireSixIncl_reads]
  simp only [originalSixChartScalar, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : HROriginalWireBase.Surface K →+* OldUPrincipal K =>
    Spec.map (CommRingCat.ofHom f)) (originalOldPuNativeDilation_over_Wire K i hi s)

#print axioms originalOldPuChartDilationLanding_over_Wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
