import D5ActualKMSpinPlusWallOpenGluingToOriginal
import D5ActualKMSpinPlusWallUSixthWirePoint
import HROriginalKMNamedSixFaithfulTarget

/-! The true published Wire projection on both actual spin-plus affine
legs is the single same marked surface point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalWireBase HROriginalSecondSixthGlue
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMNamedSixFaithfulTarget HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallPointToWire :
    Spec (CommRingCat.of (ActualKMSpinPlusWallBase K)) ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  exactSpecMap (actualKMSpinPlusWallWirePointRead K)

theorem actualKMSpinPlusWallUHalf_wire :
    actualKMSpinPlusWallUHalfToOriginal K ≫ originalSixWireProjection K =
      exactSpecMap (actualKMSpinPlusWallUConstantMap K) ≫ actualKMSpinPlusWallPointToWire K := by
  have h : literalSixChartIncl K none ≫ originalSixWireProjection K =
      exactSpecMap (originalSixthSurfaceScalar K) :=
    (originalSixChartRing_actual_projection K none).symm
  rw [actualKMSpinPlusWallUHalfToOriginal, Category.assoc, h]
  simpa only [actualKMSpinPlusWallPointToWire, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
    congrArg (fun f : HROriginalWireBase.Surface K →+* ActualKMSpinPlusWallUSixthOpen K => Spec.map (CommRingCat.ofHom f))
      (actualKMSpinPlusWallOriginalUSixthWirePoint K)

theorem actualKMSpinPlusWallVHalf_wire :
    actualKMSpinPlusWallVHalfToOriginal K ≫ originalSixWireProjection K =
      exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)) ≫
        actualKMSpinPlusWallPointToWire K := by
  have h : literalSixChartIncl K (some (2 : Fin 5)) ≫ originalSixWireProjection K =
      exactSpecMap (originalPivotSurfaceScalar K 2) :=
    (originalSixChartRing_actual_projection K (some (2 : Fin 5))).symm
  rw [actualKMSpinPlusWallVHalfToOriginal, Category.assoc, h]
  simpa only [actualKMSpinPlusWallPointToWire, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
    congrArg (fun f : HROriginalWireBase.Surface K →+* Polynomial (ActualKMSpinPlusWallBase K) => Spec.map (CommRingCat.ofHom f))
      (actualKMSpinPlusWallOriginalVPivotWirePoint K)

#print axioms actualKMSpinPlusWallUHalf_wire
#print axioms actualKMSpinPlusWallVHalf_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
