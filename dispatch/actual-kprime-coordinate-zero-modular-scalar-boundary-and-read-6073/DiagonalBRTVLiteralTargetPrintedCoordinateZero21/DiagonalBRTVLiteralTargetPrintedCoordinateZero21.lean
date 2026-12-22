import HigherReconstruction.DiagonalBRTVLiteralNativeScalarChartRead21
import HigherReconstruction.DiagonalBRTVPrintedFoldModelCoordinateBoundary21
import HigherReconstruction.DiagonalBRTVLiteralTargetDualGeneratorDerivedAction21

/-! Join the checked native model primitive with the exact scalar
chart read. The existing derived criterion is used only at the
original printed right Fold. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}

private theorem mapPrintedScalarBoundary21 {C D : Table.{u,v,w} k S}
    (J : C.Arrow D) (X : S) (z : (C.hom X X).X 0)
    (b : C.DegreeMinusOneBoundary21 X z) :
    D.DegreeMinusOneBoundary21 X ((J.f X X).app 0 z) := by
  obtain ⟨h,hh⟩ := b
  refine ⟨(J.f X X).app (-1) h,?_⟩
  exact ((J.f X X).comm (-1) h).trans
    (congrArg (fun x : (C.hom X X).X ((-1 : ℤ)+1) => (J.f X X).app ((-1 : ℤ)+1) x) hh)

#print axioms mapPrintedScalarBoundary21
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

theorem literalTargetCoordinatePrintedFold_boundary21 (hb : Splits F b) (i : I) :
    let K₀ := nativeAllKoszulPrintedPointLabel31 hb
    (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z K₀).val := by
  let φ := algebraMap k (P k I)
  let K₀ := nativeAllKoszulPrintedPointLabel31 hb
  let xChart : ((literalTargetCoordinateTable21 F).hom K₀ K₀).X 0 :=
    (Z2.chart φ F).e K₀ K₀ 0 (printedFoldModelCoordinate21 hb i)
  have hChart : (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀ xChart :=
    Table.mapPrintedScalarBoundary21 (Z2.chart φ F).forward K₀ (printedFoldModelCoordinate21 hb i)
      (printedFoldModelCoordinate_boundary21 hb i)
  have hRead : ((Z2.literalNativeStrictScalar21 φ F (MvPowerSeries.X i)).z K₀).val = xChart :=
    Z2.literalNativeStrictScalar_chartModelId21 φ F (MvPowerSeries.X i) K₀
  change (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀
    ((Z2.literalNativeStrictScalar21 φ F (MvPowerSeries.X i)).z K₀).val
  rw [hRead]
  exact hChart

theorem literalTargetCoordinateCenter_atPrinted_zero21
    (M : Hoch.Model (literalTargetCoordinateTable21 F)) (hb : Splits F b) (i : I) :
    (literalTargetCoordinateCenter21 M i).val (nativeAllKoszulPrintedPointLabel31 hb) = 0 :=
  (literalTargetCoordinateCenter_zero_iff21 M i (nativeAllKoszulPrintedPointLabel31 hb)).mpr
    (literalTargetCoordinatePrintedFold_boundary21 hb i)

#print axioms literalTargetCoordinatePrintedFold_boundary21
#print axioms literalTargetCoordinateCenter_atPrinted_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
