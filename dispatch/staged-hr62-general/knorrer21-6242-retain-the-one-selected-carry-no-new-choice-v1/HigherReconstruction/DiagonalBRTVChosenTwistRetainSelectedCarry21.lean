import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21
import HigherReconstruction.DiagonalBRTVLiteralTargetDualGeneratorDerivedAction21

/-! Attach the carry of the already recorded literal image to the
same two signed boundary families. This declaration receives V and Z
as terms, with their actual qR. It cannot select a new twist or image. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

def literalPairCoordinateBoundaries21 (C : Chart T b) (Z : (originalChartLiteralPointHull21 C).Obj) : Prop :=
  ∀ i : I,
    let F := C.F
    let K₁ := nativeAllKoszulPrintedPointLabel31 C.hb
    let s := Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
    (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 Z.val (s.z Z.val).val ∧
    (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₁ (s.z K₁).val

theorem retainSelectedLiteralBoundaryCarry21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z)
    (hZ : literalPairCoordinateBoundaries21 C Z) :
    (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z ∧
        literalPairCoordinateBoundaries21 C Z :=
  ⟨hE,hZ⟩

#print axioms literalPairCoordinateBoundaries21
#print axioms retainSelectedLiteralBoundaryCarry21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
