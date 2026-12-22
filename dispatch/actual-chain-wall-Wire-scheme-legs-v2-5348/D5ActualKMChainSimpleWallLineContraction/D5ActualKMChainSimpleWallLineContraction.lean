import D5ActualKMChainSimpleWallLineToOriginal
import D5ActualKMChainSimpleWallWirePointRead
import D5ActualNativeRelativeP1HomExt
import HROriginalKMNamedSixFaithfulTarget

/-! The actual glued relative line over each genuine adjacent moment
wall is contracted to its literal wall point by the original Wire map.
Both affine checks use the same original polynomial-ring scalar. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMPrincipalRingScheme
open HROriginalWireBase HROriginalFirstWire HROriginalSecondSixthGlue
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMNamedSixFaithfulTarget HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

def actualKMChainSimpleWallPointToWire :
    lineBase (ActualKMChainSimpleWallBase K j) ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  exactSpecMap (actualKMChainSimpleWallWirePointRead K j)

private theorem actualKMChainSimpleWall_wire_projection (r : Fin 5) :
    literalSixChartIncl K (some r) ≫ originalSixWireProjection K =
      exactSpecMap (originalPivotSurfaceScalar K r) :=
  (originalSixChartRing_actual_projection K (some r)).symm

theorem actualKMChainSimpleWallWire_affine (right : Bool) :
    exactSpecMap ((nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j)).comp
        (actualKMChainSimpleWallPivotRead K j right)) ≫
      literalSixChartIncl K (some (actualKMChainSimpleWallPivotIndex j right)) ≫ originalSixWireProjection K =
    lineAffineToBase (ActualKMChainSimpleWallBase K j) ≫ actualKMChainSimpleWallPointToWire K j := by
  rw [actualKMChainSimpleWall_wire_projection K (actualKMChainSimpleWallPivotIndex j right)]
  simp only [lineAffineToBase, actualKMChainSimpleWallPointToWire, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : HROriginalWireBase.Surface K →+* LineAffineRing (ActualKMChainSimpleWallBase K j) =>
    Spec.map (CommRingCat.ofHom f)) (actualKMChainSimpleWallWirePointRead_affine K j right)

theorem actualKMChainSimpleWallLineToOriginal_wire :
    actualKMChainSimpleWallLineToOriginal K j ≫ originalSixWireProjection K =
      lineToBase (ActualKMChainSimpleWallBase K j) ≫ actualKMChainSimpleWallPointToWire K j := by
  apply nativeMarkedP1_hom_ext (ActualKMChainSimpleWallBase K j)
  intro right
  cases right
  · calc
      _ = actualKMChainWallLineLeftMap K j ≫ literalSixChartIncl K (some j.castSucc) ≫ originalSixWireProjection K := by
        rw [← Category.assoc, actualKMChainSimpleWallLineToOriginal_left, Category.assoc]
      _ = lineAffineToBase (ActualKMChainSimpleWallBase K j) ≫ actualKMChainSimpleWallPointToWire K j :=
        actualKMChainSimpleWallWire_affine K j false
      _ = _ := by rw [← Category.assoc, lineInclude_toBase]
  · calc
      _ = actualKMChainWallLineRightMap K j ≫ literalSixChartIncl K (some j.succ) ≫ originalSixWireProjection K := by
        rw [← Category.assoc, actualKMChainSimpleWallLineToOriginal_right, Category.assoc]
      _ = lineAffineToBase (ActualKMChainSimpleWallBase K j) ≫ actualKMChainSimpleWallPointToWire K j :=
        actualKMChainSimpleWallWire_affine K j true
      _ = _ := by rw [← Category.assoc, lineInclude_toBase]

#print axioms actualKMChainSimpleWallWire_affine
#print axioms actualKMChainSimpleWallLineToOriginal_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
